import Mathlib.Tactic

namespace GSD21.AllocationLoss

open scoped BigOperators

/-- Interior allocation version. p is the normalized priced flow norm, and r
is the implemented fraction of the budget. Variance and graph assumptions do
not enter this algebraic identity. -/
theorem normalized_loss {E : Type*} [Fintype E] (p r : E → ℝ)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (hrp : ∀ i, 0 < r i) :
    ∑ i, p i ^ 2 / r i = 1 + ∑ i, (p i - r i) ^ 2 / r i := by
  have he : ∀ i, p i ^ 2 / r i = (p i - r i)^2 / r i + (p i + p i - r i) := by
    intro i
    field_simp [ne_of_gt (hrp i)]
    ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hr]
  ring

/-- The minimum for fixed normalized flow is attained only at its own
weighted allocation, when an interior such allocation is possible. -/
theorem minimum_and_equality {E : Type*} [Fintype E] (p r : E → ℝ)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (hrp : ∀ i, 0 < r i) :
    1 ≤ ∑ i, p i ^ 2 / r i ∧ ((∑ i, p i ^ 2 / r i) = 1 ↔ ∀ i, p i = r i) := by
  have hn : ∀ i, 0 ≤ (p i - r i)^2 / r i := fun i => div_nonneg (sq_nonneg _) (hrp i).le
  rw [normalized_loss p r hp hr hrp]
  constructor
  · linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)]
  · constructor
    · intro h i
      have hj := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => (p j - r j)^2 / r j) (fun j _ => hn j) (Finset.mem_univ i)
      have hz : (p i - r i)^2 / r i = 0 := le_antisymm (by linarith) (hn i)
      have hnum := (div_eq_zero_iff.mp hz).resolve_right (hrp i).ne'
      nlinarith
    · intro h
      simp [h]

/-- Restore the dimensions a²/C when edge e's priced magnitude is a*p_e.
C*r_e is its allocated resource; the fixed-flow edge energy is their
squared-magnitude-over-resource ratio. -/
theorem dimensional_loss {E : Type*} [Fintype E] (p r : E → ℝ) (a C : ℝ)
    (hC : 0 < C) (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (hrp : ∀ i, 0 < r i) :
    ∑ i, (a * p i)^2 / (C * r i) = (a^2/C) * (1 + ∑ i, (p i - r i)^2 / r i) := by
  rw [← normalized_loss p r hp hr hrp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hC.ne', (hrp i).ne']
  ring

end GSD21.AllocationLoss
