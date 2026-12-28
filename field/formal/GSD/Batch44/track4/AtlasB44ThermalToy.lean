import Mathlib.Tactic

/-! C35R-X1: finite scalar comparison of two prescribed target partitions.
This file does not assert any physical implementation. -/
namespace GSD44.ThermalToy

open scoped BigOperators
noncomputable section

def ratio (m n r : ℝ) : ℝ := m / (r*n)

/-- The abstract supplied finite-span expression; m and n are the sizes
of the two target regions (allowed to be real for the stated relaxation). -/
def error (levels : ℕ) (m n r : ℝ) : ℝ :=
  max n (m * ratio m n r ^ (levels-1)) /
    ((m+n) * ∑ j ∈ Finset.range levels, ratio m n r ^ j)

theorem one_level_formula (m n r : ℝ) :
    error 1 m n r = max m n / (m+n) := by
  simp [error, Finset.sum_range_one, max_comm]

/-- At one level and r=2, balancing the prescribed ideal region sizes
changes the scalar error from 2/3 to 1/2. -/
theorem one_level_comparison :
    error 1 1 1 2 = 1/2 ∧ error 1 2 1 2 = 2/3 ∧
    error 1 1 1 2 < error 1 2 1 2 := by
  rw [one_level_formula, one_level_formula]
  norm_num [max_def]

/-- At two levels with r=2 and n=1 the relaxed partition parameter has
this exact algebraic expression. -/
theorem two_level_formula (m : ℝ) :
    error 2 m 1 2 = max 1 (m^2/2) / ((m+1)*(1+m/2)) := by
  unfold error ratio
  norm_num [Finset.sum_range_succ]
  congr 1; ring_nf

/-- The archived N=2 scalar comparison: Gibbs matching gives 1/3,
while the displayed relaxed ratio sqrt(2) gives a strictly smaller value. -/
theorem two_level_comparison :
    error 2 2 1 2 = 1/3 ∧ error 2 (Real.sqrt 2) 1 2 < error 2 2 1 2 := by
  have hm : error 2 2 1 2 = 1/3 := by
    rw [two_level_formula]
    norm_num [max_def]
  refine ⟨hm,?_⟩
  rw [hm, two_level_formula, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2)]
  rw [show (2:ℝ) / 2 = 1 by norm_num, max_self]
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hh : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hgt : 1 < Real.sqrt 2 := by nlinarith
  apply (div_lt_iff (show 0 < (Real.sqrt 2+1)*(1+Real.sqrt 2/2) by positivity)).2
  nlinarith

end
end GSD44.ThermalToy
