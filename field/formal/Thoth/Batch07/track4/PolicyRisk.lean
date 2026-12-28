import Mathlib.Tactic
namespace CSC07.Risk
open BigOperators
variable {I : Type} [Fintype I]
def risk (p c : I → ℝ) := ∑ i, p i * c i
noncomputable def tv (q p : I → ℝ) := ∑ i, max (q i - p i) 0
theorem variation_bound (q p c : I → ℝ) (B : ℝ) (c0 : ∀ i, 0 ≤ c i) (cB : ∀ i, c i ≤ B) :
    risk q c - risk p c ≤ tv q p * B := by
  classical
  rw [risk,risk, ←Finset.sum_sub_distrib, tv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [←sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (c0 i)).trans
    (mul_le_mul_of_nonneg_left (cB i) (le_max_right _ _))
theorem tv_swap (p q : I → ℝ) (total : (∑ i, p i) = ∑ i, q i) : tv p q = tv q p := by
  have h : tv p q - tv q p = (∑ i, p i) - ∑ i, q i := by
    unfold tv
    rw [←Finset.sum_sub_distrib, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (p i) (q i) with hi | hi
    · rw [max_eq_right (by linarith : p i - q i ≤ 0), max_eq_left (by linarith : 0 ≤ q i - p i)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ p i - q i), max_eq_right (by linarith : q i - p i ≤ 0)]
      ring
  linarith
theorem absolute_bound (q p c : I → ℝ) (total : (∑ i, p i) = ∑ i, q i)
    (B : ℝ) (lo : ∀ i, 0 ≤ c i) (hi : ∀ i, c i ≤ B) :
    |risk q c - risk p c| ≤ tv q p * B := by
  have hc := variation_bound p q c B lo hi
  rw [tv_swap p q total] at hc
  exact abs_le.mpr ⟨by linarith, variation_bound q p c B lo hi⟩
theorem excess {Pol : Type} (L E : Pol → ℝ) (a b : Pol) (eps opt : ℝ)
    (uniform : ∀ i, |L i-E i| ≤ eps) (selected : E a ≤ E b + opt) :
    L a - L b ≤ 2*eps+opt := by
  have sa := (abs_le.mp (uniform a)).2
  have sb := (abs_le.mp (uniform b)).1
  linarith
theorem corrected_expectation (p c prob : I → ℝ) (positive : ∀ i, 0 < prob i) :
    (∑ i, p i * prob i * (c i / prob i)) = risk p c := by
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt (positive i)]
  ring
end CSC07.Risk
