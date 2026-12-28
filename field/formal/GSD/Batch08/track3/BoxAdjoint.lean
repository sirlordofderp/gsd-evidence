import Mathlib.Tactic
namespace GSD8.BoxAdjoint
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
/-- The coordinate bounds are individually selectable and include both endpoints. -/
theorem upper (c r x : ι → ℝ) (hx : ∀ i, |x i| ≤ r i) :
    ∑ i, c i * x i ≤ ∑ i, |c i| * r i := by
  apply Finset.sum_le_sum
  intro i _
  calc c i * x i ≤ |c i * x i| := le_abs_self _
       _ = |c i| * |x i| := abs_mul _ _
       _ ≤ _ := mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
noncomputable def corner (c r : ι → ℝ) (i : ι) : ℝ := if 0 ≤ c i then r i else -r i
theorem corner_feasible (c r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∀ i, |corner c r i| ≤ r i := by
  intro i
  unfold corner
  split <;> simp [abs_of_nonneg (hr i)]
theorem corner_attains (c r : ι → ℝ) :
    ∑ i, c i * corner c r i = ∑ i, |c i| * r i := by
  apply Finset.sum_congr rfl
  intro i _
  unfold corner
  split
  next h => rw [abs_of_nonneg h]
  next h => rw [abs_of_neg (lt_of_not_ge h), mul_neg, neg_mul]
theorem exact_radius (c r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (bound : ℝ) :
    (∀ x : ι → ℝ, (∀ i, |x i| ≤ r i) → ∑ i, c i * x i ≤ bound) ↔
      ∑ i, |c i| * r i ≤ bound := by
  constructor
  · intro h
    simpa [corner_attains] using h (corner c r) (corner_feasible c r hr)
  · intro h x hx
    exact le_trans (upper c r x hx) h
end GSD8.BoxAdjoint
