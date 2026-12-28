import MathlibBinomialTail
import MathlibBinaryCover

open UCFH.RobustCounting UCFH.BinaryCover
namespace UCFH.RobustLinear

variable {V I : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

theorem binary_robust_catalog (tests : Finset I) (forms : I → V →ₗ[Bit] Bit)
    (nonzero : ∀ i ∈ tests, forms i ≠ 0) (k need : ℕ)
    (bound : tests.card * binomialTail k need < 2^k) :
    ∃ probes : List V, probes.length = k ∧
      ∀ i ∈ tests, need ≤ (probes.filter fun x => decide (forms i x = 1)).length := by
  classical
  by_cases hn : tests.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hn
    let choices : Finset V := Finset.univ
    let q : ℕ := (choices.filter fun x => forms i₀ x = 1).card
    have bal (i : I) (hi : i ∈ tests) :
        2 * (choices.filter fun x => forms i x = 1).card = choices.card := by
      obtain ⟨v, hv⟩ := nonzero_has_hit (forms i) (nonzero i hi)
      exact binary_balanced (forms i) v hv
    have hq : 2 * q = choices.card := bal i₀ hi₀
    have hits : ∀ i ∈ tests, (choices.filter fun x => forms i x = 1).card = q := by
      intro i hi
      have h := bal i hi
      omega
    have misses : ∀ i ∈ tests, (choices.filter fun x => ¬ forms i x = 1).card = q := by
      intro i hi
      have hn := Fintype.card_subtype_compl (fun x : V => forms i x = 1)
      rw [Fintype.card_subtype, Fintype.card_subtype] at hn
      change (choices.filter fun x => ¬ forms i x = 1).card =
        choices.card - (choices.filter fun x => forms i x = 1).card at hn
      rw [hits i hi] at hn
      omega
    have hpos : 0 < q := by
      have hp : 0 < choices.card := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
      omega
    have budget : potential tests q k (fun _ => need) < choices.card^k := by
      simp only [potential, tail_eq_binomial, Finset.sum_const, nsmul_eq_mul]
      rw [← hq, mul_pow, Nat.mul_comm (2^k)]
      exact Nat.mul_lt_mul_of_pos_left bound (pow_pos hpos k)
    obtain ⟨p, hl, _, hd⟩ :=
      robust_hit_count (fun x i => forms i x = 1) choices tests q k need hits misses budget
    exact ⟨p, hl, hd⟩
  · refine ⟨List.replicate k 0, by simp, ?_⟩
    intro i hi
    exact False.elim (hn ⟨i, hi⟩)

theorem bit_sub_one_iff_ne (a b : Bit) : a - b = 1 ↔ a ≠ b := by
  have h : ∀ a b : Bit, a - b = 1 ↔ a ≠ b := by decide
  exact h a b

theorem robust_common_probes [Fintype I] [DecidableEq I]
    (forms : I → V →ₗ[Bit] Bit) (inj : Function.Injective forms) (k e : ℕ)
    (budget : ((Finset.univ : Finset (I × I)).filter fun t => t.1 ≠ t.2).card *
      binomialTail k (2*e+1) < 2^k) :
    ∃ probes : List V, probes.length = k ∧ ∀ i j, i ≠ j →
      2*e+1 ≤ (probes.filter fun x => decide (forms i x ≠ forms j x)).length := by
  let tests := (Finset.univ : Finset (I × I)).filter fun t => t.1 ≠ t.2
  let diff : I × I → V →ₗ[Bit] Bit := fun t => forms t.1 - forms t.2
  have hn : ∀ t ∈ tests, diff t ≠ 0 := by
    intro t ht hz
    exact (Finset.mem_filter.mp ht).2 (inj (sub_eq_zero.mp hz))
  obtain ⟨probes, hlen, hm⟩ := binary_robust_catalog tests diff hn k (2*e+1) budget
  refine ⟨probes, hlen, ?_⟩
  intro i j hij
  have ht : (i,j) ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have h := hm (i,j) ht
  have hpred : (fun x => decide (diff (i,j) x = 1)) =
      (fun x => decide (forms i x ≠ forms j x)) := by
    funext x
    have he : (diff (i,j) x = 1) = (forms i x ≠ forms j x) :=
      propext (bit_sub_one_iff_ne (forms i x) (forms j x))
    simp [he]
  rw [hpred] at h
  exact h

#print axioms binary_robust_catalog
#print axioms robust_common_probes

end UCFH.RobustLinear
