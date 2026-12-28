import MathlibQuadraticPivot
import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.QuadraticRankDrop

open UCFH.QuadraticPivot
variable {V : Type*} [AddCommGroup V] [Module K V]

def projectionLinear (B : V →ₗ[K] V →ₗ[K] K) (u v : V) : V →ₗ[K] V where
  toFun := projected B u v
  map_add' := by
    intro x y
    simp only [projected, map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' := by
    intro a x
    simp [projected, smul_add, mul_smul, smul_eq_mul]

def residualLinear (B : V →ₗ[K] V →ₗ[K] K) (u v : V) : V →ₗ[K] V →ₗ[K] K :=
  B.comp (projectionLinear B u v)

theorem residualLinear_apply (B : V →ₗ[K] V →ₗ[K] K) (u v x y : V) :
    residualLinear B u v x y = residual B u v x y :=
  projection_eval B u v x y

theorem module_add_self (x : V) : x + x = 0 := by
  rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]

theorem recover_projection (B : V →ₗ[K] V →ₗ[K] K) (u v x : V) :
    projected B u v x + B x v • u + B x u • v = x := by
  unfold projected
  calc
    x + B x u • v + B x v • u + B x v • u + B x u • v =
        x + (B x u • v + B x u • v) + (B x v • u + B x v • u) := by abel
    _ = x := by rw [module_add_self, module_add_self, add_zero, add_zero]

def radicalEquiv (B : V →ₗ[K] V →ₗ[K] K) {u v : V}
    (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1) (hvu : B v u = 1) :
    LinearMap.ker (residualLinear B u v) ≃ₗ[K] (LinearMap.ker B × (K × K)) where
  toFun x :=
    (⟨projected B u v x.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩,
      (B x.val v, B x.val u))
  invFun t := ⟨t.1.val + t.2.1 • u + t.2.2 • v, by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [residualLinear_apply]
    exact residual_from_radical_components B hu hv huv hvu
      (fun z => congrArg (fun r : V →ₗ[K] K => r z) (LinearMap.mem_ker.mp t.1.property)) t.2.1 t.2.2 y⟩
  left_inv x := Subtype.ext (recover_projection B u v x.val)
  right_inv t := by
    rcases t with ⟨w,⟨a,b⟩⟩
    have hw (y : V) : B w.val y = 0 := congrArg (fun r : V →ₗ[K] K => r y) (LinearMap.mem_ker.mp w.property)
    let z := w.val + a • u + b • v
    have hzv : B z v = a := by simp [z, map_add, map_smul, hw, huv, hv, smul_eq_mul]
    have hzu : B z u = b := by simp [z, map_add, map_smul, hw, hvu, hu, smul_eq_mul]
    have hproj : projected B u v z = w.val := by
      unfold projected
      rw [hzv,hzu]
      change w.val + a • u + b • v + b • v + a • u = w.val
      calc
        _ = w.val + (a • u + a • u) + (b • v + b • v) := by abel
        _ = w.val := by rw [module_add_self, module_add_self, add_zero, add_zero]
    exact Prod.ext (Subtype.ext hproj) (Prod.ext hzv hzu)
  map_add' := by
    intro x y
    apply Prod.ext
    · apply Subtype.ext
      exact (projectionLinear B u v).map_add x.val y.val
    · apply Prod.ext <;> simp
  map_smul' := by
    intro a x
    apply Prod.ext
    · apply Subtype.ext
      exact (projectionLinear B u v).map_smul a x.val
    · apply Prod.ext <;> simp

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem radical_rank_add_two [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K) {u v : V}
    (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1) (hvu : B v u = 1) :
    FiniteDimensional.finrank K (LinearMap.ker (residualLinear B u v)) =
      FiniteDimensional.finrank K (LinearMap.ker B) + 2 := by
  rw [LinearEquiv.finrank_eq (radicalEquiv B hu hv huv hvu)]
  simp [FiniteDimensional.finrank_prod]

theorem polar_rank_drop_two [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K) {u v : V}
    (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1) (hvu : B v u = 1) :
    FiniteDimensional.finrank K (LinearMap.range (residualLinear B u v)) + 2 =
      FiniteDimensional.finrank K (LinearMap.range B) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker B
  have h₂ := LinearMap.finrank_range_add_finrank_ker (residualLinear B u v)
  rw [radical_rank_add_two B hu hv huv hvu] at h₂
  omega

#print axioms radicalEquiv
#print axioms radical_rank_add_two
#print axioms polar_rank_drop_two

end UCFH.QuadraticRankDrop
