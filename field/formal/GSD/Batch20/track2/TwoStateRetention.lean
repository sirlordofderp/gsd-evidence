import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace GSD20.TwoStateRetention

/-- Time correlation for the source's centered ±1 symmetric two-state readout. -/
noncomputable def correlation (k t : ℝ) := Real.exp ((-2*k)*t)
noncomputable def readError (k t : ℝ) := (1 - correlation k t)/2
noncomputable def integratedPrice (k : ℝ) := 1/(2*k)

/-- The proposed mismatch probability starts at zero and solves the two-state
forward equation: flux in k(1-p), flux out kp. -/
theorem error_initial_and_flux (k t : ℝ) :
    readError k 0 = 0 ∧
    HasDerivAt (readError k) (k*(1-readError k t) - k*readError k t) t := by
  constructor
  · simp [readError, correlation]
  · have h := (((hasDerivAt_id t).const_mul (-2*k)).exp)
    have hh := ((h.const_sub (1:ℝ)).div_const 2)
    convert hh using 1
    simp [readError, correlation, id]
    ring

open MeasureTheory Set in
theorem integrated_correlation {k : ℝ} (hk : 0 < k) :
    (∫ t in Ioi 0, correlation k t) = integratedPrice k := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0
    (show 0 < 2*k by positivity)
  simpa only [correlation, neg_mul, mul_zero, integral_exp_neg_Ioi_zero,
    smul_eq_mul, mul_one, integratedPrice, one_div] using h

/-- For any positive observation horizon, faster kinetics lower the source's
integrated covariance price but increase the passive read error. -/
theorem faster_sampling_worse_retention {k K t : ℝ} (hk : 0 < k)
    (hf : k < K) (ht : 0 < t) :
    integratedPrice K < integratedPrice k ∧ readError k t < readError K t := by
  constructor
  · unfold integratedPrice
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  · have h : ((-2:ℝ)*K)*t < (-2*k)*t := by
      apply mul_lt_mul_of_pos_right _ ht
      linarith
    have he := Real.exp_lt_exp.mpr h
    unfold readError correlation
    linarith

end GSD20.TwoStateRetention
