import Mathlib.Tactic
namespace GSD16.FourStateCubicAlias
/-! Historical C45B-X2.  Four unnormalised weights (u+x,u-x,u+y,u-y)
are coded by their common offset and two opposing contrasts. -/
def rotX (x y : ℚ) := (3*x-4*y)/5
def rotY (x y : ℚ) := (4*x+3*y)/5
def dot (x y r s : ℚ) := x*r+y*s
def mixed (u x y v r s w h k : ℚ) :=
  (u+x)*(v+r)*(w+h)+(u-x)*(v-r)*(w-h)+
  (u+y)*(v+s)*(w+k)+(u-y)*(v-s)*(w-k)
theorem rotate_dot (x y r s : ℚ) :
    dot (rotX x y) (rotY x y) (rotX r s) (rotY r s) = dot x y r s := by
  unfold dot rotX rotY
  ring
theorem mixed_decompose (u x y v r s w h k : ℚ) :
    mixed u x y v r s w h k =
    4*u*v*w+2*u*dot r s h k+2*v*dot x y h k+2*w*dot x y r s := by
  unfold mixed dot
  ring
theorem mixed_invariant (u x y v r s w h k : ℚ) :
    mixed u (rotX x y) (rotY x y) v (rotX r s) (rotY r s) w (rotX h k) (rotY h k)
    = mixed u x y v r s w h k := by
  simp only [mixed_decompose, rotate_dot]
theorem fourth_gap (u d : ℚ) :
    (u+d)^4 + (u-d)^4 + u^4 + u^4 -
    ((u+3*d/5)^4+(u-3*d/5)^4+(u+4*d/5)^4+(u-4*d/5)^4) = 576*d^4/625 := by ring
end GSD16.FourStateCubicAlias
