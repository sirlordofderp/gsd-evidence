import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset

namespace GSD27.EquilibriumRates
open scoped BigOperators
noncomputable section

/-- Off-diagonal jump rate from a state of mass m along an edge of conductance c. -/
def rate (m c : ℝ) : ℝ := c / m

theorem rate_nonnegative {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) : 0 ≤ rate m c :=
  div_nonneg hc hm.le

theorem stationary_flux {m : ℝ} (hm : 0 < m) (c : ℝ) : m * rate m c = c := by
  simp [rate, div_eq_mul_inv, mul_left_comm m, hm.ne', mul_assoc]

theorem detailed_balance {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (c : ℝ) :
    m * rate m c = n * rate n c := by rw [stationary_flux hm, stationary_flux hn]

variable {V E : Type*} [Fintype E]
variable (mass : V → ℝ) (hmass : ∀ i, 0 < mass i)
variable (s t : E → V) (c : E → ℝ)

/-- Group the generator's off-diagonal differences by undirected edge. -/
def drift (f : V → ℝ) :=
  ∑ e : E, (mass (s e) * rate (mass (s e)) (c e) * (f (t e) - f (s e))
    + mass (t e) * rate (mass (t e)) (c e) * (f (s e) - f (t e)))

theorem stationary_observable (f : V → ℝ) : drift mass s t c f = 0 := by
  unfold drift
  apply Finset.sum_eq_zero
  intro e _
  rw [stationary_flux (hmass _), stationary_flux (hmass _), ← mul_add]
  simp

theorem mean_jump_rate :
    (∑ e : E, (mass (s e) * rate (mass (s e)) (c e)
      + mass (t e) * rate (mass (t e)) (c e))) = 2 * ∑ e : E, c e := by
  simp_rw [stationary_flux (hmass _)]
  simp [two_mul,Finset.sum_add_distrib]

end
end GSD27.EquilibriumRates
