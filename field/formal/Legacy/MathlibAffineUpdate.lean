import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Quotient

namespace UCFH.AffineUpdate

variable {K V W : Type*} [Field K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

def StableKernel (S : V →ₗ[K] W) (A : V →ₗ[K] V) : Prop :=
  LinearMap.ker S ≤ LinearMap.ker (S.comp A)

theorem stable_iff_invariant (S : V →ₗ[K] W) (A : V →ₗ[K] V) :
    StableKernel S A ↔ ∀ v ∈ LinearMap.ker S, A v ∈ LinearMap.ker S := by
  constructor
  · intro h v hv
    apply LinearMap.mem_ker.mpr
    exact LinearMap.mem_ker.mp (h hv)
  · intro h v hv
    apply LinearMap.mem_ker.mpr
    exact LinearMap.mem_ker.mp (h v hv)

theorem affine_projected_equal (S : V →ₗ[K] W) (A : V →ₗ[K] V) (b : V)
    (h : StableKernel S A) {x y : V} (hxy : S x = S y) :
    S (A x + b) = S (A y + b) := by
  have hm : x - y ∈ LinearMap.ker S := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, hxy, sub_self]
  have hz := LinearMap.mem_ker.mp (h hm)
  have he : S (A x) = S (A y) := by
    apply sub_eq_zero.mp
    simpa only [LinearMap.comp_apply, map_sub] using hz
  rw [map_add, map_add, he]

theorem stable_of_affine_projected_equal
    (S : V →ₗ[K] W) (A : V →ₗ[K] V) (b : V)
    (h : ∀ x y, S x = S y → S (A x + b) = S (A y + b)) :
    StableKernel S A := by
  intro v hv
  have h0 : S v = S 0 := by
    rw [LinearMap.mem_ker.mp hv, map_zero]
  have he := h v 0 h0
  rw [map_zero A, zero_add, map_add] at he
  apply LinearMap.mem_ker.mpr
  change S (A v) = 0
  exact add_right_cancel (he.trans (zero_add (S b)).symm)

theorem affine_projected_iff
    (S : V →ₗ[K] W) (A : V →ₗ[K] V) (b : V) :
    StableKernel S A ↔ ∀ x y, S x = S y → S (A x + b) = S (A y + b) :=
  ⟨fun h _ _ hxy => affine_projected_equal S A b h hxy,
    stable_of_affine_projected_equal S A b⟩

def linear_step (S : V →ₗ[K] W) (A : V →ₗ[K] V) (h : StableKernel S A) :
    (V ⧸ LinearMap.ker S) →ₗ[K] W :=
  (LinearMap.ker S).liftQ (S.comp A) h

theorem linear_step_commutes (S : V →ₗ[K] W) (A : V →ₗ[K] V)
    (h : StableKernel S A) :
    (linear_step S A h).comp (LinearMap.ker S).mkQ = S.comp A :=
  Submodule.liftQ_mkQ (LinearMap.ker S) (S.comp A) h

def affine_step (S : V →ₗ[K] W) (A : V →ₗ[K] V) (b : V)
    (h : StableKernel S A) (z : V ⧸ LinearMap.ker S) : W :=
  linear_step S A h z + S b

theorem affine_step_commutes (S : V →ₗ[K] W) (A : V →ₗ[K] V)
    (b : V) (h : StableKernel S A) (x : V) :
    affine_step S A b h ((LinearMap.ker S).mkQ x) = S (A x + b) := by
  have he := LinearMap.congr_fun (linear_step_commutes S A h) x
  change linear_step S A h ((LinearMap.ker S).mkQ x) = S (A x) at he
  unfold affine_step
  rw [he, map_add]

#print axioms stable_iff_invariant
#print axioms affine_projected_equal
#print axioms stable_of_affine_projected_equal
#print axioms affine_projected_iff
#print axioms linear_step_commutes
#print axioms affine_step_commutes

end UCFH.AffineUpdate
