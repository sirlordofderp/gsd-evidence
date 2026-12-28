import Mathlib.Tactic

namespace GSD12.SectorRisk

noncomputable def risk (u : ℝ) := (1 - Real.sqrt (1-u))/2

theorem correction_identity {u : ℝ} (h : u ≤ 1) :
    risk u - u/4 = (1-Real.sqrt (1-u))^2/4 := by
  unfold risk
  nlinarith [Real.sq_sqrt (show 0 ≤ 1-u by linarith)]

theorem correction_bounds {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1) :
    0 ≤ risk u - u/4 ∧ risk u - u/4 ≤ u^2/4 := by
  rw [correction_identity h]
  let a := Real.sqrt (1-u)
  have hs : a^2 = 1-u := Real.sq_sqrt (by linarith)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : a ≤ 1 := by nlinarith [sq_nonneg (a-1)]
  have hlow : 1-a ≤ u := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
  change 0 ≤ (1-a)^2/4 ∧ (1-a)^2/4 ≤ u^2/4
  constructor
  · positivity
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (show 0 ≤ u+(1-a) by linarith)]

theorem finite_risk_remainder {ι : Type*} (S : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) :
    0 ≤ ∑ i ∈ S, w i * (risk (u i) - u i/4) ∧
    (∑ i ∈ S, w i * (risk (u i) - u i/4)) ≤ ∑ i ∈ S, w i * (u i^2/4) := by
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (correction_bounds (hu i hi).1 (hu i hi).2).1
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (correction_bounds (hu i hi).1 (hu i hi).2).2 (hw i hi)

end GSD12.SectorRisk
