import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace GSD.B22.CorrectedReLUClock

/-- The list contains precisely the active atoms for this interval.
An entry stores (mass, initial weight). Inactive atoms are not counted. -/
abbrev Atoms := List (ℝ × ℝ)

def moment (k : ℕ) : Atoms → ℝ
  | [] => 0
  | (m,w)::as => m*w^k + moment k as

def speed (t0 t1 t2 u : ℝ) : ℝ :=
  1+t1-(t0+t2)*u+(t1-1)*u^2

def clock (as : Atoms) (u : ℝ) := speed (moment 0 as) (moment 1 as) (moment 2 as) u

theorem cons_speed (m w : ℝ) (as : Atoms) (u : ℝ) :
    clock ((m,w)::as) u = clock as u + m*(w-u)*(1-u*w) := by
  simp [clock,speed,moment]
  ring

theorem speed_lower (as : Atoms) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : ∀ a ∈ as, 0 ≤ a.1 ∧ u ≤ a.2 ∧ a.2 ≤ 1) :
    1-u^2 ≤ clock as u := by
  induction as with
  | nil => simp [clock,speed,moment]
  | cons a as ih =>
    rcases a with ⟨m,w⟩
    have ha := h (m,w) (by simp)
    have hmw : 0 ≤ m ∧ u ≤ w ∧ w ≤ 1 := ha
    have hw : u*w ≤ 1 := (mul_le_mul_of_nonneg_left hmw.2.2 hu).trans (by simpa using hu1)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [cons_speed]
    exact le_add_of_le_of_nonneg ht
      (mul_nonneg (mul_nonneg hmw.1 (sub_nonneg.mpr hmw.2.1)) (sub_nonneg.mpr hw))

theorem endpoint_moments (as : Atoms) (h : ∀ a ∈ as, a.2 = 1) (k : ℕ) :
    moment k as = moment 0 as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨m,w⟩
    have hw : w = 1 := h (m,w) (by simp)
    simp [moment, hw, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem final_speed (as : Atoms) (u : ℝ) (h : ∀ a ∈ as, a.2 = 1) :
    clock as u = 1-u^2 + moment 0 as*(1-u)^2 := by
  unfold clock
  rw [endpoint_moments as h 1, endpoint_moments as h 2]
  unfold speed
  ring

theorem pure_final_iff (as : Atoms) (u : ℝ) (hu : u < 1)
    (h : ∀ a ∈ as, a.2 = 1) :
    clock as u = 1-u^2 ↔ moment 0 as = 0 := by
  rw [final_speed as u h]
  have hn : (1-u)^2 ≠ 0 := pow_ne_zero _ (ne_of_gt (sub_pos.mpr hu))
  constructor
  · intro he
    exact (mul_eq_zero.mp (show moment 0 as*(1-u)^2 = 0 by linarith)).resolve_right hn
  · rintro hm; simp [hm]

/-- The corrected last-region ODE becomes linear under the ratio A=(1+u)/(1-u). -/
theorem endpoint_ratio_deriv (u : ℝ → ℝ) (s b : ℝ) (hs : u s < 1)
    (hd : HasDerivAt u (1-(u s)^2+b*(1-u s)^2) s) :
    HasDerivAt (fun t => (1+u t)/(1-u t)) (2*((1+u s)/(1-u s)) + 2*b) s := by
  have hn : 1-u s ≠ 0 := ne_of_gt (sub_pos.mpr hs)
  convert (HasDerivAt.const_add 1 hd).div (HasDerivAt.const_sub 1 hd) hn using 1
  field_simp
  ring

/-- A genuine calculus check of the projective recipe from the report, only
at points at which the denominator is nonzero. No existence/solver claim. -/
theorem riccati_of_linear_pair (a b c s : ℝ) (Y Z : ℝ → ℝ) (hz : Z s ≠ 0)
    (hy : HasDerivAt Y (b/2*Y s + c*Z s) s)
    (hd : HasDerivAt Z (-a*Y s - b/2*Z s) s) :
    HasDerivAt (fun t => Y t / Z t)
      (a*(Y s/Z s)^2 + b*(Y s/Z s) + c) s := by
  convert hy.div hd hz using 1
  field_simp
  ring

end GSD.B22.CorrectedReLUClock
