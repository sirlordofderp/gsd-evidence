import MathlibRobustCounting

open scoped BigOperators
namespace UCFH.BiasedRobust
open UCFH.ConditionalChoice UCFH.RobustCounting

def bad (N a : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 0 else 1
  | r+1, d => (N-a) * bad N a r d + a * bad N a r (d-1)

theorem bad_mono (N a r : ℕ) : Monotone (bad N a r) := by
  induction r with
  | zero =>
    intro x y h
    by_cases hx : x = 0
    · simp [bad, hx]
    · have hy : y ≠ 0 := by omega
      simp [bad, hx, hy]
  | succ r ih =>
    intro x y h
    simp only [bad]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih h))
      (Nat.mul_le_mul_left _ (ih (by omega : x-1 ≤ y-1)))

theorem redistribute (N a hit miss L R : ℕ) (h : a ≤ hit)
    (hN : hit+miss=N) (hLR : L ≤ R) :
    hit * L + miss * R ≤ (N-a)*R + a*L := by
  have hh : hit = a+(hit-a) := by omega
  have hm : N-a = (hit-a)+miss := by omega
  calc
    hit * L + miss * R = a*L + (hit-a)*L + miss*R := by
      conv_lhs => rw [show hit * L = a*L+(hit-a)*L by
        calc
          hit * L = (a+(hit-a))*L := congrArg (fun x => x*L) hh
          _ = _ := Nat.add_mul ..]
    _ ≤ a*L + (hit-a)*R + miss*R :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hLR) _) _
    _ = (N-a)*R + a*L := by rw [hm, Nat.add_mul]; ac_rfl

variable {C T : Type*}
variable (good : C → T → Prop) [∀ c t, Decidable (good c t)]

theorem test_step (choices : Finset C) (a r d : ℕ) (t : T)
    (h : a ≤ (choices.filter fun c => good c t).card) :
    (∑ c ∈ choices, bad choices.card a r (if good c t then d-1 else d)) ≤
      bad choices.card a (r+1) d := by
  have hf : (∑ c ∈ choices, bad choices.card a r (if good c t then d-1 else d)) =
      ∑ c ∈ choices, ((if good c t then bad choices.card a r (d-1) else 0) +
        (if ¬good c t then bad choices.card a r d else 0)) := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases z : good c t <;> simp [z]
  rw [hf, Finset.sum_add_distrib, filter_constant, filter_constant, bad]
  have hN : (choices.filter fun c => good c t).card +
      (choices.filter fun c => ¬good c t).card = choices.card := by
    have he : (∑ c ∈ choices, ((if good c t then (1:ℕ) else 0) +
        (if ¬good c t then 1 else 0))) = ∑ _ ∈ choices, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases z : good c t <;> simp [z]
    rw [Finset.sum_add_distrib, filter_constant, filter_constant] at he
    simpa using he
  exact redistribute _ _ _ _ _ _ h hN (bad_mono _ _ _ (by omega))

def potential (tests : Finset T) (N a r : ℕ) (d : T → ℕ) : ℕ :=
  ∑ t ∈ tests, bad N a r (d t)

theorem branch_upper (choices : Finset C) (tests : Finset T) (a r : ℕ) (d : T → ℕ)
    (hit : ∀ t ∈ tests, a ≤ (choices.filter fun c => good c t).card) :
    (∑ c ∈ choices, potential tests choices.card a r (step good d c)) ≤
      potential tests choices.card a (r+1) d := by
  unfold potential step
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun t ht => test_step good choices a r (d t) t (hit t ht))

theorem robust_biased_hit_count (choices : Finset C) (tests : Finset T) (a k need : ℕ)
    (hit : ∀ t ∈ tests, a ≤ (choices.filter fun c => good c t).card)
    (budget : tests.card * bad choices.card a k need < choices.card^k) :
    ∃ word : List C, word.length = k ∧ (∀ c ∈ word, c ∈ choices) ∧
      ∀ t ∈ tests, need ≤ (word.filter fun c => decide (good c t)).length := by
  have hb : potential tests choices.card a k (fun _ => need) < choices.card^k := by
    simpa [potential, nsmul_eq_mul] using budget
  obtain ⟨word, hlen, hlegal, hz⟩ :=
    eliminate_bad_count choices (step good) (potential tests choices.card a)
      (fun r d => branch_upper good choices tests a r d hit) k (fun _ => need) hb
  refine ⟨word, hlen, hlegal, ?_⟩
  intro t ht
  have hle : bad choices.card a 0 (follow (step good) (fun _ => need) word t) ≤
      potential tests choices.card a 0 (follow (step good) (fun _ => need) word) :=
    Finset.single_le_sum
      (f := fun t => bad choices.card a 0 (follow (step good) (fun _ => need) word t))
      (fun _ _ => Nat.zero_le _) ht
  rw [hz] at hle
  have hz' : follow (step good) (fun _ => need) word t = 0 := by
    by_contra hbad
    simp [bad, hbad] at hle
  rw [follow_deficit] at hz'
  exact Nat.sub_eq_zero_iff_le.mp hz'

#print axioms bad_mono
#print axioms redistribute
#print axioms branch_upper
#print axioms robust_biased_hit_count

end UCFH.BiasedRobust
