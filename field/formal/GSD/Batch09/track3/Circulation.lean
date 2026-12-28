import Mathlib.Tactic
namespace GSD9.Circulation
/-- Squared current divided by density squared, at the stated Gaussian/scalar model. -/
def normSq (m g q a x y : ℝ) : ℝ :=
  (-m*g*x+q*a*y)^2 + (-m*g*y-q*a*x)^2

theorem split_energy (m g q a x y : ℝ) :
    normSq m g q a x y = (m^2*g^2 + q^2*a^2)*(x^2+y^2) := by
  unfold normSq; ring

theorem normalized_split (m t g q a x y : ℝ) (hm : 0 < m) (ht : 0 < t) :
    normSq m g q a x y / (t*m) =
    (m*g^2 + q^2*a^2/m)*(x^2+y^2)/t := by
  rw [split_energy]; field_simp; ring

/-- At Gibbs (g = 0), unit mobility/temperature/stiffness, evaluate at (1,0). -/
theorem stationary_family (q : ℝ) : normSq 1 0 q 1 1 0 = q^2 := by
  rw [split_energy]; ring

theorem no_fixed_upper_bound (B : ℝ) (h : 0 ≤ B) :
    ∃ q : ℝ, B < normSq 1 0 q 1 1 0 := by
  refine ⟨B+1, ?_⟩
  rw [stationary_family]; nlinarith [sq_nonneg B]
end GSD9.Circulation
