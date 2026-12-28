import Mathlib.Tactic
namespace GSD16.ThreeStatePairAlias
/-! Historical C45B-X1.  The explicit orthogonal transformation and
the cubic separation are polynomial identities over the rationals. -/
def a (x y z : ℚ) := (6*x-2*y+3*z)/7
def b (x y z : ℚ) := (-2*x+3*y+6*z)/7
def c (x y z : ℚ) := (3*x+6*y-2*z)/7
theorem total (x y z : ℚ) : a x y z+b x y z+c x y z=x+y+z := by
  unfold a b c
  ring
theorem pair (x y z r s t : ℚ) :
    a x y z*a r s t + b x y z*b r s t + c x y z*c r s t = x*r+y*s+z*t := by
  unfold a b c
  ring
theorem mixed_uniform (u d : ℚ) :
    a (u+d) u u = u+6*d/7 ∧ b (u+d) u u = u-2*d/7 ∧
    c (u+d) u u = u+3*d/7 := by
  unfold a b c
  constructor
  · ring
  constructor <;> ring
theorem cubic_gap (u d : ℚ) :
    (u+d)^3+u^3+u^3 -
      ((u+6*d/7)^3+(u-2*d/7)^3+(u+3*d/7)^3) = 108*d^3/343 := by ring
end GSD16.ThreeStatePairAlias
