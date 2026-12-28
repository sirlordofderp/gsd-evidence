import Mathlib.Tactic

namespace GSD09.AnchorGain
/-- Error multiplier of the mass bound at zero noise, apart from 2ε. -/
noncomputable def gain (a Δ : ℝ) := (1+a)^2/(a*Δ)

theorem gain_floor {a Δ : ℝ} (ha : 0<a) (hΔ : 0<Δ) :
    4/Δ ≤ gain a Δ := by
  unfold gain
  rw [div_le_div_iff (by positivity : 0<Δ) (by positivity : 0<a*Δ)]
  have h := mul_nonneg (sq_nonneg (a-1)) hΔ.le
  nlinarith

theorem equality_iff {a Δ : ℝ} (ha : 0<a) (hΔ : 0<Δ) :
    gain a Δ = 4/Δ ↔ a=1 := by
  unfold gain
  rw [div_eq_div_iff (by positivity : a*Δ ≠ 0) hΔ.ne']
  constructor
  · intro h
    have hz : (a-1)^2 * Δ = 0 := by nlinarith only [h]
    have h2 := (mul_eq_zero.mp hz).resolve_right hΔ.ne'
    nlinarith only [h2]
  · rintro rfl; ring

/-- Reciprocal perturbation at separated positive score gaps; reversing the
two anchor labels when necessary makes the exact gap positive. -/
theorem reciprocal_bound {m δ e γ δ' : ℝ} (hm : 0 ≤ m) (hg : 0 < γ)
    (hδ : γ ≤ δ) (herr : |δ'-δ| ≤ e) (hsmall : e < γ) :
    |m/δ' - m/δ| ≤ m*e/(γ*(γ-e)) := by
  have hp : 0 < δ := lt_of_lt_of_le hg hδ
  have hε := (abs_le.mp herr).1
  have hlo : γ - e ≤ δ' := by linarith
  have hp' : 0 < δ' := by linarith
  have hk : γ*(γ-e) ≤ δ'*δ := by
    rw [mul_comm δ' δ]; exact mul_le_mul hδ hlo (by linarith) hp.le
  have hi : m/δ' - m/δ = m*(δ-δ')/(δ'*δ) := by
    field_simp [hp.ne',hp'.ne']; ring
  rw [hi,abs_div,abs_mul,abs_of_nonneg hm,abs_of_pos (mul_pos hp' hp),abs_sub_comm δ δ']
  calc
    _ ≤ (m * |δ' - δ|)/(γ*(γ-e)) := div_le_div_of_le_left (mul_nonneg hm (abs_nonneg _)) (mul_pos hg (by linarith)) hk
    _ ≤ _ := (div_le_div_right (mul_pos hg (by linarith))).2 (mul_le_mul_of_nonneg_left herr hm)

end GSD09.AnchorGain
