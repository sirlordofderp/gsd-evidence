import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Prod

/- Ω100 C93/G1. V is the joint tangent space; R includes both prior retained
   observations and the public event, T is the new tag's linear part. -/
namespace GSD.B26.ConditionedTag

variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

theorem tag_fiber (R : V →ₗ[K] W) (T : V →ₗ[K] Z) (v : V) (b z : Z) :
    (∃ x, R x = R v ∧ T x + b = z) ↔
      z - (T v + b) ∈ LinearMap.range (T.domRestrict (LinearMap.ker R)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x - v, ?_⟩, ?_⟩
    · change R (x - v) = 0
      rw [map_sub, hx, sub_self]
    · simp [map_sub]
  · rintro ⟨t, ht⟩
    refine ⟨v + (t : V), ?_, ?_⟩
    · rw [map_add, show R (t : V) = 0 from t.property, add_zero]
    · change T (t : V) = z - (T v + b) at ht
      rw [map_add, ht]
      abel

theorem innovation_rank [FiniteDimensional K V]
    (R : V →ₗ[K] W) (T : V →ₗ[K] Z) :
    FiniteDimensional.finrank K (LinearMap.range (T.domRestrict (LinearMap.ker R))) =
      FiniteDimensional.finrank K (LinearMap.range (R.prod T)) -
      FiniteDimensional.finrank K (LinearMap.range R) := by
  let P := LinearMap.ker R
  let J := LinearMap.ker (R.prod T)
  have hJP : J ≤ P := by
    dsimp [J, P]
    rw [LinearMap.ker_prod]
    exact inf_le_left
  have hsub : LinearMap.ker (T.domRestrict P) = J.comap P.subtype := by
    ext x
    change T (x : V) = 0 ↔ (R (x : V), T (x : V)) = 0
    have hr : R (x : V) = 0 := x.property
    simp [hr, Prod.ext_iff]
  have heq : FiniteDimensional.finrank K (LinearMap.ker (T.domRestrict P)) =
      FiniteDimensional.finrank K J := by
    rw [hsub]
    exact (Submodule.comapSubtypeEquivOfLe hJP).finrank_eq
  have h1 := R.finrank_range_add_finrank_ker
  have h2 := (R.prod T).finrank_range_add_finrank_ker
  have h3 := (T.domRestrict P).finrank_range_add_finrank_ker
  rw [heq] at h3
  dsimp [P, J] at h3
  omega

end GSD.B26.ConditionedTag
