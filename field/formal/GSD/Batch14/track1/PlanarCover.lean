import Mathlib.Tactic
namespace GSD14.PlanarCover

/-- Squared Euclidean distance, not the product supremum metric. -/
def sqDist (x y : ℝ × ℝ) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

/-- The boundary case for the pairwise diameter test: all three sides have length 2r. -/
theorem sides (r : ℝ) :
    ∃ h : ℝ, 0 ≤ h ∧ h^2 = 3*r^2 ∧
      sqDist (-r,0) (r,0) = (2*r)^2 ∧
      sqDist (-r,0) (0,h) = (2*r)^2 ∧ sqDist (r,0) (0,h) = (2*r)^2 := by
  let h := Real.sqrt (3*r^2)
  have hh : h^2 = 3*r^2 := Real.sq_sqrt (by positivity)
  refine ⟨h, Real.sqrt_nonneg _, hh, ?_, ?_, ?_⟩ <;>
    simp only [sqDist, sub_zero, zero_sub, neg_sq] <;> nlinarith

/-- Every pair passing the diameter test has an admissible midpoint at radius r.
Together with no_common_reply, this separates pairwise and joint feasibility. -/
theorem pair_has_reply (r : ℝ) (p q : ℝ × ℝ)
    (h : sqDist p q ≤ (2*r)^2) :
    ∃ m, sqDist m p ≤ r^2 ∧ sqDist m q ≤ r^2 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  refine ⟨((a+c)/2,(b+d)/2), ?_, ?_⟩ <;> unfold sqDist at * <;> dsimp at * <;> nlinarith

/-- At a common admissible squared radius R, the centroid bound is necessary. -/
theorem radius_lower (r h R : ℝ) (hh : h^2 = 3*r^2) (c : ℝ × ℝ)
    (a : sqDist c (-r,0) ≤ R) (b : sqDist c (r,0) ≤ R) (d : sqDist c (0,h) ≤ R) :
    4*r^2/3 ≤ R := by
  rcases c with ⟨x,y⟩
  simp only [sqDist, sub_neg_eq_add, sub_zero] at a b d
  nlinarith [sq_nonneg x, sq_nonneg (3*y-h)]

/-- Centroid attains that radius; no compactness or argmin premise. -/
theorem radius_attained (r h : ℝ) (hh : h^2 = 3*r^2) :
    ∃ c : ℝ × ℝ, sqDist c (-r,0) = 4*r^2/3 ∧
      sqDist c (r,0) = 4*r^2/3 ∧ sqDist c (0,h) = 4*r^2/3 := by
  refine ⟨(0,h/3), ?_, ?_, ?_⟩ <;> unfold sqDist <;> dsimp <;> nlinarith

/-- Thus with tolerance r>0 the three closed balls do not share a reply. -/
theorem no_common_reply (r h : ℝ) (hr : 0 < r) (hh : h^2 = 3*r^2) :
    ¬ ∃ c, sqDist c (-r,0) ≤ r^2 ∧ sqDist c (r,0) ≤ r^2 ∧ sqDist c (0,h) ≤ r^2 := by
  rintro ⟨c,a,b,d⟩
  have hbound := radius_lower r h (r^2) hh c a b d
  nlinarith [sq_pos_of_pos hr]

end GSD14.PlanarCover
#print axioms GSD14.PlanarCover.sides
#print axioms GSD14.PlanarCover.radius_lower
#print axioms GSD14.PlanarCover.radius_attained
#print axioms GSD14.PlanarCover.no_common_reply
#print axioms GSD14.PlanarCover.pair_has_reply
