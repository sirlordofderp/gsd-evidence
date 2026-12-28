import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! BRG-055. Symmetric two-state holding and its scalar forward equation.
Units, rate calibration and Arrhenius modelling are physical inputs, not conclusions. -/
namespace GSD32.TwoStateHold
noncomputable section
open Set

/-- Probability flux into mismatch minus flux out. -/
def flux (k e : ℝ) : ℝ := k * (1-e) - k*e

/-- State `true` is a mismatch relative to the stored target;
`false` denotes a match. -/
def mass (e : ℝ) (i : Bool) : ℝ := if i then e else 1-e

def Q (k : ℝ) (i j : Bool) : ℝ := if i = j then -k else k

def forward (k e : ℝ) (j : Bool) : ℝ :=
  mass e false * Q k false j + mass e true * Q k true j

/-- The finite rate matrix has exactly one jump of rate k per state.
The true column in the row-mass forward equation is the mismatch flux. -/
theorem forward_equation_flux (k e : ℝ) :
    Q k false true = k ∧ Q k true false = k ∧
    (∀ i, Q k i false + Q k i true = 0) ∧
    mass e false + mass e true = 1 ∧
    forward k e false = -(flux k e) ∧
    forward k e true = flux k e ∧
    flux k e = k * (1-2*e) := by
  refine ⟨by simp [Q], by simp [Q], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [Q]
  · simp [mass]
  · simp [forward, mass, Q, flux]; ring
  · simp [forward, mass, Q, flux]; ring
  · unfold flux; ring

def error (k p t : ℝ) : ℝ := 1/2 + (p-1/2) * Real.exp ((-2*k)*t)

theorem explicit_solution (k p : ℝ) :
    error k p 0 = p ∧ ∀ t, HasDerivAt (error k p) (flux k (error k p t)) t := by
  constructor
  · simp [error]
  · intro t
    have h := (((hasDerivAt_id t).const_mul (-2*k)).exp.const_mul (p-1/2)).const_add (1/2)
    convert h using 1
    simp only [flux, error, id_eq]
    ring

/-- Uniqueness on a physical hold interval. No two-sided endpoint
derivatives or differentiability beyond the hold interval are assumed. -/
theorem unique_solution {k t : ℝ} (ht : 0 ≤ t) {e : ℝ → ℝ}
    (hc : ContinuousOn e (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt e (flux k (e s)) s) :
    e t = error k (e 0) t := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact (explicit_solution k (e 0)).1.symm
  let g (s : ℝ) := (e s-1/2) * Real.exp ((2*k)*s)
  have hgc : ContinuousOn g (Icc 0 t) :=
    (hc.sub continuousOn_const).mul (Real.continuous_exp.comp_continuousOn
      (continuous_const.mul continuous_id).continuousOn)
  have hg (s) (hs : s ∈ Ioo 0 t) : HasDerivAt g 0 s := by
    have h := ((hd s hs).sub_const (1/2)).mul (((hasDerivAt_id s).const_mul (2*k)).exp)
    convert h using 1
    simp only [flux, id_eq]
    ring
  obtain ⟨s, _hs, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) ht' hgc hg
  have h0 : g t = g 0 := sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht'.ne'))
  have hp := congrArg (fun z : ℝ => z * Real.exp ((-2*k)*t)) h0
  have hexp : Real.exp ((2*k)*t) * Real.exp ((-2*k)*t) = 1 := by
    rw [← Real.exp_add, show (2*k)*t+(-2*k)*t=0 by ring, Real.exp_zero]
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hp
  rw [mul_assoc, hexp, mul_one] at hp
  unfold error
  linarith

/-- The analytical solution remains a probability for nonnegative time/rate
when started from an arbitrary probability. -/
theorem error_probability {k p t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hp : p ∈ Icc (0:ℝ) 1) : error k p t ∈ Icc (0:ℝ) 1 := by
  set x := Real.exp ((-2*k)*t)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have h0 := mul_nonneg hp.1 hx0
  have h1 := mul_nonneg (sub_nonneg.mpr hp.2) hx0
  change 0 ≤ 1/2+(p-1/2)*x ∧ 1/2+(p-1/2)*x ≤ 1
  constructor <;> linarith

theorem unique_equilibrium {k e : ℝ} (hk : 0 < k) :
    flux k e = 0 ↔ e = 1/2 := by
  rw [show flux k e = k * (1-2*e) by unfold flux; ring]
  constructor
  · intro h; have hh := (mul_eq_zero.mp h).resolve_left hk.ne'; linarith
  · rintro rfl; ring

/-- Only a nonzero hold and biased preparation can distinguish rates via
the exact error curve. In particular an equilibrium-only read never does. -/
theorem equal_error_iff (k K p t : ℝ) :
    error k p t = error K p t ↔ k = K ∨ p = 1/2 ∨ t = 0 := by
  constructor
  · intro h
    by_cases hp : p = 1/2
    · exact Or.inr (Or.inl hp)
    by_cases ht : t = 0
    · exact Or.inr (Or.inr ht)
    have hmul : (p-1/2)*Real.exp ((-2*k)*t) = (p-1/2)*Real.exp ((-2*K)*t) := by
      exact add_left_cancel h
    have he := Real.exp_injective (mul_left_cancel₀ (sub_ne_zero.mpr hp) hmul)
    have ht' : -2*k = -2*K := mul_right_cancel₀ ht he
    exact Or.inl (by linarith)
  · rintro (rfl | rfl | rfl) <;> simp [error]

end
end GSD32.TwoStateHold
