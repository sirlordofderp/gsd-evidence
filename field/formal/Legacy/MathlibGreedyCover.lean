import MathlibCoverage

open scoped BigOperators

namespace UCFH.Coverage
variable {X T : Type*}
variable (good : X → T → Prop) [∀ (x : X) (t : T), Decidable (good x t)]

theorem score_add_remaining (ts : Finset T) (x : X) :
    score good ts x + (ts.filter fun t => ¬ good x t).card = ts.card := by
  rw [← indicator_card ts (fun t => ¬ good x t)]
  unfold score
  rw [← Finset.sum_add_distrib]
  have hs : (∑ t ∈ ts, ((if good x t then (1 : ℕ) else 0) +
      (if ¬ good x t then (1 : ℕ) else 0))) = ∑ _t ∈ ts, (1 : ℕ) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : good x t <;> simp [h]
  rw [hs]
  simp

theorem balanced_short_cover (xs : Finset X) (ts : Finset T) (k : ℕ)
    (hne : xs.Nonempty)
    (balanced : ∀ t ∈ ts, 2 * (xs.filter fun x => good x t).card = xs.card)
    (bound : ts.card < 2^k) :
    ∃ picks : List X, picks.length ≤ k ∧
      (∀ x ∈ picks, x ∈ xs) ∧
      (∀ t ∈ ts, ∃ x ∈ picks, good x t) := by
  induction k generalizing ts with
  | zero =>
    refine ⟨[], by simp, ?_, ?_⟩
    · intro x hx
      simp at hx
    · intro t ht
      have hlow := Finset.card_pos.mpr (show ts.Nonempty from ⟨t, ht⟩)
      rw [pow_zero] at bound
      omega
  | succ k ih =>
    obtain ⟨x, hx, hcov⟩ := exists_half good xs ts hne balanced
    let rem := ts.filter (fun t => ¬ good x t)
    have hl : rem.card ≤ score good ts x := remaining_le_covered good ts x hcov
    have hdouble : rem.card + rem.card ≤ ts.card := by
      calc
        _ ≤ score good ts x + rem.card := Nat.add_le_add_right hl _
        _ = _ := score_add_remaining good ts x
    have hsmall : rem.card < 2^k := by
      apply lt_of_not_ge
      intro hlarge
      have hsum := Nat.add_le_add hlarge hlarge
      have hsum' : 2^k + 2^k ≤ ts.card := le_trans hsum hdouble
      have hpower : 2^k + 2^k = (2 : ℕ)^(k+1) := by
        rw [pow_succ, mul_two]
      rw [hpower] at hsum'
      exact (not_lt_of_ge hsum') bound
    have hbal : ∀ t ∈ rem, 2 * (xs.filter fun x => good x t).card = xs.card := by
      intro t ht
      exact balanced t (Finset.mem_filter.mp ht).1
    obtain ⟨tail, hlen, hin, hall⟩ := ih rem hbal hsmall
    refine ⟨x :: tail, Nat.succ_le_succ hlen, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact hx
      · exact hin y hy
    · intro t ht
      by_cases h : good x t
      · exact ⟨x, List.mem_cons_self _ _, h⟩
      · have hr : t ∈ rem := Finset.mem_filter.mpr ⟨ht, h⟩
        obtain ⟨y, hy, hgood⟩ := hall t hr
        exact ⟨y, List.mem_cons_of_mem _ hy, hgood⟩

#print axioms score_add_remaining
#print axioms balanced_short_cover

end UCFH.Coverage
