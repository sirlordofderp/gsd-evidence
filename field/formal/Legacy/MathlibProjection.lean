import Mathlib.LinearAlgebra.Dual

namespace UCFH.Projection

variable {K X Y : Type*} [Field K]
variable [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y]

theorem equality_of_vanishing (U V : Submodule K Y) (hUV : U ≤ V)
    (h : ∀ f : Module.Dual K Y, (∀ z ∈ U, f z = 0) → ∀ z ∈ V, f z = 0) :
    U = V := by
  have anti : U.dualAnnihilator ≤ V.dualAnnihilator := by
    intro f hf
    exact (Submodule.mem_dualAnnihilator (W := V) f).mpr
      (h f ((Submodule.mem_dualAnnihilator (W := U) f).mp hf))
  exact le_antisymm hUV (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp anti)

def VanishesPullback (p : X →ₗ[K] Y) (U : Submodule K X)
    (f : Module.Dual K Y) : Prop :=
  ∀ x ∈ U, f (p x) = 0

theorem pullback_iff_on_image (p : X →ₗ[K] Y) (U : Submodule K X)
    (f : Module.Dual K Y) :
    VanishesPullback p U f ↔ ∀ y ∈ U.map p, f y = 0 := by
  constructor
  · intro h y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact h x hx
  · intro h x hx
    exact h (p x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

theorem projection_iff_pullback (p : X →ₗ[K] Y) (U V : Submodule K X) :
    U.map p = V.map p ↔ ∀ f : Module.Dual K Y,
      VanishesPullback p U f ↔ VanishesPullback p V f := by
  constructor
  · intro he f
    rw [pullback_iff_on_image, pullback_iff_on_image, he]
  · intro h
    apply Subspace.dualAnnihilator_inj.mp
    ext f
    rw [Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator,
      ← pullback_iff_on_image, ← pullback_iff_on_image]
    exact h f

theorem lift_same_affine_projection (p : X →ₗ[K] Y) (U V : Submodule K X)
    (he : U.map p = V.map p) (base v : X) (hv : v ∈ V) :
    ∃ u ∈ U, p (base + u) = p (base + v) := by
  have hmem : p v ∈ V.map p := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
  rw [← he] at hmem
  rcases Submodule.mem_map.mp hmem with ⟨u, hu, huval⟩
  exact ⟨u, hu, by rw [map_add, map_add, huval]⟩

#print axioms equality_of_vanishing
#print axioms pullback_iff_on_image
#print axioms projection_iff_pullback
#print axioms lift_same_affine_projection

end UCFH.Projection
