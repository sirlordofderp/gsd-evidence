import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic.Ring

namespace UCFH.QuadraticPivot

abbrev K := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module K V]

def residual (B : V →ₗ[K] V →ₗ[K] K) (u v x y : V) : K :=
  B x y + B x u * B v y + B x v * B u y

def projected (B : V →ₗ[K] V →ₗ[K] K) (u v x : V) : V :=
  x + B x u • v + B x v • u

theorem projection_eval (B : V →ₗ[K] V →ₗ[K] K) (u v x y : V) :
    B (projected B u v x) y = residual B u v x y := by
  simp [projected, residual, smul_eq_mul, add_assoc]

theorem additive_self (a : K) : a + a = 0 := by
  have h : ∀ a : K, a+a=0 := by decide
  exact h a

theorem projected_pair (B : V →ₗ[K] V →ₗ[K] K) {u v : V}
    (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1) (hvu : B v u = 1)
    (x : V) : B (projected B u v x) u = 0 ∧ B (projected B u v x) v = 0 := by
  constructor
  · rw [projection_eval]
    simp [residual, hu, hvu, additive_self]
  · rw [projection_eval]
    simp [residual, hv, huv, additive_self]

theorem residual_left_pivot (B : V →ₗ[K] V →ₗ[K] K) {u v : V}
    (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1) (hvu : B v u = 1)
    (y : V) : residual B u v u y = 0 ∧ residual B u v v y = 0 := by
  constructor
  · simp [residual, hu, huv, additive_self]
  · simp [residual, hv, hvu, ← add_assoc, additive_self]

theorem residual_radical_iff (B : V →ₗ[K] V →ₗ[K] K) (u v x : V) :
    (∀ y, residual B u v x y = 0) ↔ ∀ y, B (projected B u v x) y = 0 := by
  simp only [projection_eval]

theorem residual_from_radical_components
    (B : V →ₗ[K] V →ₗ[K] K) {u v w : V}
    (hu : B u u = 0) (hv : B v v = 0) (huv : B u v = 1) (hvu : B v u = 1)
    (hw : ∀ y, B w y = 0) (a b : K) (y : V) :
    residual B u v (w + a • u + b • v) y = 0 := by
  obtain ⟨hl,hr⟩ := residual_left_pivot B hu hv huv hvu y
  have hd (x₁ x₂ : V) : residual B u v (x₁+x₂) y =
      residual B u v x₁ y + residual B u v x₂ y := by
    simp only [residual, map_add, LinearMap.add_apply]
    ring
  have hs (c : K) (x : V) : residual B u v (c • x) y = c * residual B u v x y := by
    simp [residual, smul_eq_mul]
    ring
  rw [hd, hd, hs, hs, hl, hr]
  simp [residual, hw]

#print axioms projection_eval
#print axioms projected_pair
#print axioms residual_left_pivot
#print axioms residual_radical_iff
#print axioms residual_from_radical_components

end UCFH.QuadraticPivot
