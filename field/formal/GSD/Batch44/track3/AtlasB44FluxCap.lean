import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! C14B-T2, elementary capped-flow inequality only. The positive directional
flows are already supplied. No stationarity, inference, or heat law is proved. -/
namespace GSD44.FluxCap
noncomputable section
open scoped BigOperators

theorem traffic_ratio (a b : ℝ) :
    ((a+b)+(a-b))/((a+b)-(a-b)) = a/b := by
  rw [show a+b+(a-b) = 2*a by ring, show a+b-(a-b) = 2*b by ring]
  exact mul_div_mul_left _ _ (by norm_num)

theorem affinity_abs_le (a b R : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ab : a/b ≤ R) (ba : b/a ≤ R) : |Real.log (a/b)| ≤ Real.log R := by
  have h₁ := Real.log_le_log (div_pos ha hb) ab
  have h₂ := Real.log_le_log (div_pos hb ha) ba
  apply abs_le.mpr
  refine ⟨?_, h₁⟩
  have inv : Real.log (b/a) = -Real.log (a/b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
    ring
  rw [inv, neg_le] at h₂
  exact h₂

/-- Positive flows give the same orientation for current and affinity. -/
theorem signed_edge_eq_unsigned (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a-b)*Real.log (a/b) = |a-b| *|Real.log (a/b)| := by
  have h : 0 ≤ (a-b)*Real.log (a/b) := by
    by_cases e : b ≤ a
    · have hdiv : 1 ≤ a/b := (le_div_iff hb).2 (by simpa using e)
      exact mul_nonneg (sub_nonneg.mpr e) (Real.log_nonneg hdiv)
    · have he : a ≤ b := le_of_not_ge e
      have hdiv : a/b ≤ 1 := (div_le_iff hb).2 (by simpa using he)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
        (Real.log_nonpos (div_pos ha hb).le hdiv)
  rw [← abs_mul, abs_of_nonneg h]

/-- An individual edge contributes at most its current magnitude times log R. -/
theorem edge_cap_bound (a b R : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ab : a/b ≤ R) (ba : b/a ≤ R) :
    (a-b)*Real.log (a/b) ≤ |a-b| *Real.log R := by
  rw [signed_edge_eq_unsigned a b ha hb]
  exact mul_le_mul_of_nonneg_left (affinity_abs_le a b R ha hb ab ba) (abs_nonneg _)

def totalCurrent {E : Type} (edges : Finset E) (a b : E → ℝ) : ℝ :=
  ∑ e in edges, |a e-b e|

def fluxExpression {E : Type} (edges : Finset E) (a b : E → ℝ) : ℝ :=
  ∑ e in edges, (a e-b e)*Real.log (a e/b e)

/-- With the ratio cap on both orientations, the finite numerical expression
is nonnegative and no larger than J log R. The empty edge set is allowed. -/
theorem finite_flux_cap {E : Type} (edges : Finset E) (a b : E → ℝ) (R : ℝ)
    (ha : ∀ e ∈ edges, 0 < a e) (hb : ∀ e ∈ edges, 0 < b e)
    (ab : ∀ e ∈ edges, a e/b e ≤ R) (ba : ∀ e ∈ edges, b e/a e ≤ R) :
    0 ≤ fluxExpression edges a b ∧
      fluxExpression edges a b ≤ totalCurrent edges a b * Real.log R := by
  constructor
  · unfold fluxExpression
    apply Finset.sum_nonneg
    intro e he
    rw [signed_edge_eq_unsigned _ _ (ha e he) (hb e he)]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · unfold fluxExpression totalCurrent
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e he
    exact edge_cap_bound _ _ _ (ha e he) (hb e he) (ab e he) (ba e he)

end
end GSD44.FluxCap
