import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GSD.B24.SectorMidpointRisk

/-- Squared Euclidean risk of a deterministic planar codepoint (a,b) at phase t. -/
noncomputable def risk (r t a b : ℝ) : ℝ :=
  (r * Real.cos t - a)^2 + (r * Real.sin t - b)^2

/-- The two endpoints alone force the sector lower bound. The surplus also identifies
the only center that can attain that bound on the whole sector. -/
theorem endpoint_sum (r u a b : ℝ) :
    risk r u a b + risk r (-u) a b =
    2*((r*Real.cos u-a)^2+b^2+(r*Real.sin u)^2) := by
  simp only [risk, Real.cos_neg, Real.sin_neg]
  ring

theorem endpoint_lower {r u a b R : ℝ} (hp : risk r u a b ≤ R)
    (hn : risk r (-u) a b ≤ R) : (r*Real.sin u)^2 ≤ R := by
  nlinarith [endpoint_sum r u a b, sq_nonneg (r*Real.cos u-a), sq_nonneg b]

/-- Every angle in a half-width-u sector lies within the endpoint risk of its
chord midpoint, for sectors of full width at most π. -/
theorem midpoint_upper {r u t : ℝ} (hu : u ≤ Real.pi / 2) (ht : |t| ≤ u) :
    risk r t (r*Real.cos u) 0 ≤ (r*Real.sin u)^2 := by
  have hu0 : 0 ≤ u := (abs_nonneg t).trans ht
  have hcos : Real.cos u ≤ Real.cos t := by
    rw [← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos]) ht
  have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu⟩
  have h : 0 ≤ r^2*Real.cos u*(Real.cos t-Real.cos u) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hcu) (sub_nonneg.2 hcos)
  unfold risk
  nlinarith only [h, mul_eq_zero_of_left (sub_eq_zero.2 (Real.sin_sq_add_cos_sq t)) (r^2),
     mul_eq_zero_of_left (sub_eq_zero.2 (Real.sin_sq_add_cos_sq u)) (r^2)]

/-- Exact optimum on a supplied sector. No premise about the shape of the other
cells of a many-codepoint partition occurs here. -/
theorem budget_iff {r u R : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.pi / 2) :
    (∃ a b : ℝ, ∀ t : ℝ, |t| ≤ u → risk r t a b ≤ R) ↔ (r*Real.sin u)^2 ≤ R := by
  constructor
  · rintro ⟨a, b, h⟩
    exact endpoint_lower (h u (by simp [abs_of_nonneg hu0])) (h (-u) (by simp [abs_of_nonneg hu0]))
  · intro h
    exact ⟨_, 0, fun _ ht => (midpoint_upper hu ht).trans h⟩

theorem optimal_center_unique {r u a b : ℝ} (hu0 : 0 ≤ u)
    (h : ∀ t : ℝ, |t| ≤ u → risk r t a b ≤ (r*Real.sin u)^2) :
    a=r*Real.cos u ∧ b=0 := by
  have h1 := h u (by simp [abs_of_nonneg hu0])
  have h2 := h (-u) (by simp [abs_of_nonneg hu0])
  have hz : (r*Real.cos u-a)^2+b^2 ≤ 0 := by linarith [endpoint_sum r u a b]
  have z1 : (r*Real.cos u-a)^2=0 := by nlinarith [sq_nonneg b, sq_nonneg (r*Real.cos u-a)]
  have z2 : b^2=0 := by nlinarith [sq_nonneg b, sq_nonneg (r*Real.cos u-a)]
  exact ⟨by linarith [sq_eq_zero_iff.mp z1], sq_eq_zero_iff.mp z2⟩

/-- Arithmetic comparison with the archived unbiased risk expression. This does not
establish its stochastic feasibility or derive its value from an encoder. -/
theorem strict_risk_comparison {r u : ℝ} (hr : 0 < r) (hu0 : 0 < u)
    (hu : u < Real.pi / 2) : (r*Real.sin u)^2 < (r*Real.tan u)^2 := by
  have hupi : u < Real.pi := by linarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith [Real.pi_pos], hu⟩
  have hc1 : Real.cos u < 1 := by
    simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (x:=0) le_rfl hupi.le hu0
  have hst : Real.sin u < Real.tan u := by
    rw [Real.tan_eq_sin_div_cos, lt_div_iff hc]
    simpa using mul_lt_mul_of_pos_left hc1 hs
  apply sq_lt_sq'
  · linarith [mul_pos hr hs, mul_pos hr (hs.trans hst)]
  · exact mul_lt_mul_of_pos_left hst hr

end GSD.B24.SectorMidpointRisk
