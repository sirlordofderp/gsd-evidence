import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GSD.B24.ScalarDriftRigidity

/-- The common second-moment derivative on two-atom laws at fixed uncentered moment S.
All compactly supported laws in the source include these particular laws. -/
def AtomicClosure (S D : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ x y p : ℝ, 0 ≤ p → p ≤ 1 → p*x^2+(1-p)*y^2=S →
    p*(2*x*v x)+(1-p)*(2*y*v y)=D

/-- The scalar drift generator must be a multiple of the second-moment test. -/
theorem generator_identity {S D : ℝ} (hS : 0 < S) {v : ℝ → ℝ}
    (h : AtomicClosure S D v) (x : ℝ) : S*(2*x*v x)=D*x^2 := by
  have high (y : ℝ) (hy : S ≤ y^2) : S*(2*y*v y)=D*y^2 := by
    have hypos : 0 < y^2 := lt_of_lt_of_le hS hy
    have p1 : S/y^2 ≤ 1 := (div_le_one hypos).2 hy
    have hm := h y 0 (S/y^2) (div_nonneg hS.le hypos.le) p1 (by
      simp [div_mul_cancel₀ S hypos.ne'])
    simp only [mul_zero, zero_mul, add_zero] at hm
    field_simp [hypos.ne'] at hm
    linear_combination hm
  by_cases hx : S ≤ x^2
  · exact high x hx
  let b := Real.sqrt (S+1)
  have hb : b^2=S+1 := Real.sq_sqrt (by linarith)
  have hgap : 0 < b^2 - x^2 := by linarith
  have hbS : 0 < b^2-S := by linarith
  let p := (b^2-S)/(b^2-x^2)
  have hp : 0 < p := div_pos hbS hgap
  have hple : p ≤ 1 := (div_le_one hgap).2 (by linarith)
  have he : p*x^2+(1-p)*b^2=S := by
    dsimp [p]; field_simp [hgap.ne']; ring
  have hm := h x b p hp.le hple he
  have hbG := high b (by linarith)
  apply mul_left_cancel₀ hp.ne'
  linear_combination S*hm - D*he - (1-p)*hbG

/-- Continuity supplies the value at zero, where the generator alone cannot divide by x. -/
theorem rigidity {S D : ℝ} (hS : 0 < S) {v : ℝ → ℝ} (hc : Continuous v)
    (h : AtomicClosure S D v) : v = fun x => (D / (2*S))*x := by
  apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) hc (continuous_const.mul continuous_id)
  intro x hx
  have hx' : x ≠ 0 := hx
  have hden : 2*S ≠ 0 := mul_ne_zero (by norm_num) hS.ne'
  change v x = D / (2*S) * x
  field_simp [hden]
  apply mul_left_cancel₀ hx'
  linear_combination generator_identity hS h x

theorem linear_drift_closes (S a : ℝ) : AtomicClosure S (2*a*S) (fun x => a*x) := by
  intro x y p _ _ hm
  linear_combination (2*a)*hm

/-- A fixed positive second moment admits a constant derivative on its atomic fibre
exactly for the scalar linear drifts, within the continuous full-line class. -/
theorem closure_iff_linear {S : ℝ} (hS : 0 < S) {v : ℝ → ℝ} (hc : Continuous v) :
    (∃ D, AtomicClosure S D v) ↔ ∃ a : ℝ, v = fun x => a*x := by
  constructor
  · rintro ⟨D, h⟩; exact ⟨_, rigidity hS hc h⟩
  · rintro ⟨a, rfl⟩; exact ⟨_, linear_drift_closes S a⟩

/-- The archived positive-domain guard: v(x)=1/x has constant generator there. -/
theorem restricted_domain_constant {x : ℝ} (hx : 0 < x) : 2*x*(1/x)=2 := by
  field_simp [hx.ne']

theorem restricted_domain_not_linear : ¬ ∃ a : ℝ, ∀ x : ℝ, 0 < x → 1/x=a*x := by
  rintro ⟨a, h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  norm_num at h1 h2
  linarith

end GSD.B24.ScalarDriftRigidity
