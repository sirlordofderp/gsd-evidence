import Mathlib.Topology.MetricSpace.PseudoMetric
import Mathlib.Tactic.Linarith

/-! CTH-GM2: the abstract error obstruction once a colliding antipodal pair
and a nominal separation have been supplied. No rank, differential or
topological existence theorem is assumed to follow from this file. -/
namespace GSD43.AntipodalError

variable {X Z Y : Type*} [PseudoMetricSpace Y]

theorem common_code_triangle (nominal : X → Y) (code : X → Z) (out : Z → Y)
    (x y : X) (he : code x = code y) :
    dist (nominal x) (nominal y) ≤
      dist (nominal x) (out (code x)) + dist (nominal y) (out (code y)) := by
  calc
    _ ≤ dist (nominal x) (out (code x)) + dist (out (code x)) (nominal y) :=
      dist_triangle _ _ _
    _ = _ := by rw [dist_comm (out (code x)) (nominal y), he]

/-- A common code and a nominal separation of at least 2r force at least
one of the two endpoint errors to be at least r. -/
theorem collision_endpoint_floor (nominal : X → Y) (code : X → Z) (out : Z → Y)
    (x y : X) (he : code x = code y) (r : ℝ)
    (hs : 2*r ≤ dist (nominal x) (nominal y)) :
    r ≤ dist (nominal x) (out (code x)) ∨ r ≤ dist (nominal y) (out (code y)) := by
  have h := common_code_triangle nominal code out x y he
  by_contra! hn
  linarith [hn.1, hn.2]

theorem uniform_transfer (f g d : X → Y) (η ε : ℝ)
    (hη : ∀ x, dist (f x) (g x) ≤ η) (hε : ∀ x, dist (f x) (d x) ≤ ε) :
    ∀ x, dist (g x) (d x) ≤ ε+η := by
  intro x
  calc
    _ ≤ dist (g x) (f x) + dist (f x) (d x) := dist_triangle _ _ _
    _ ≤ ε+η := by rw [dist_comm (g x) (f x)]; linarith [hη x,hε x]

/-- Uniform model deviation subtracts from the two-point lower bound. -/
theorem perturbed_collision_endpoint_floor (nominal truth : X → Y) (code : X → Z)
    (out : Z → Y) (x y : X) (he : code x = code y) (r η : ℝ)
    (hs : 2*r ≤ dist (nominal x) (nominal y))
    (hη : ∀ z, dist (nominal z) (truth z) ≤ η) :
    r-η ≤ dist (truth x) (out (code x)) ∨ r-η ≤ dist (truth y) (out (code y)) := by
  have hh (z : X) := dist_triangle (nominal z) (truth z) (out (code z))
  rcases collision_endpoint_floor nominal code out x y he r hs with hx | hy
  · exact Or.inl (by linarith [hh x,hη x])
  · exact Or.inr (by linarith [hh y,hη y])

/-- If geometry separately supplies antipodal distance 2ρ, a lower
Lipschitz bound c on the nominal responses, and a collision, any true
uniform error bound is at least cρ−η. Set η=0 and truth=nominal for
the unperturbed statement. -/
theorem antipodal_uniform_error_floor [PseudoMetricSpace X]
    (nominal truth : X → Y) (code : X → Z) (out : Z → Y)
    (x y : X) (he : code x = code y) (ρ c η ε : ℝ)
    (ha : dist x y = 2*ρ)
    (hs : c * dist x y ≤ dist (nominal x) (nominal y))
    (hη : ∀ z, dist (nominal z) (truth z) ≤ η)
    (hε : ∀ z, dist (truth z) (out (code z)) ≤ ε) :
    c*ρ-η ≤ ε := by
  have hsep : 2*(c*ρ) ≤ dist (nominal x) (nominal y) := by
    rw [ha] at hs
    linarith
  rcases perturbed_collision_endpoint_floor nominal truth code out x y he (c*ρ) η hsep hη
    with hx | hy
  · exact hx.trans (hε x)
  · exact hy.trans (hε y)

end GSD43.AntipodalError
