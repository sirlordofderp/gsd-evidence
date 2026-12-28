import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Algebra.BigOperators.Group.Finset

open scoped BigOperators

namespace UCFH.Wave29

universe u v w
variable {K : Type u} {V : Type v} {G : Type w}
variable [Field K] [AddCommGroup V] [Module K V] [Group G] [Fintype G]

def leftShift (h : G) : G ≃ G where
  toFun := fun g => h * g
  invFun := fun g => h⁻¹ * g
  left_inv := by
    intro g
    simp [← mul_assoc]
  right_inv := by
    intro g
    simp [← mul_assoc]

noncomputable def average (U : G → V →ₗ[K] V) (x : V) : V :=
  ((Fintype.card G : K)⁻¹) • (∑ g : G, U g x)

theorem finite_sum_fixed
    (U : G → V →ₗ[K] V)
    (hmul : ∀ h g x, U h (U g x) = U (h * g) x)
    (h : G) (x : V) :
    U h (∑ g : G, U g x) = ∑ g : G, U g x := by
  calc
    U h (∑ g : G, U g x) = ∑ g : G, U h (U g x) := by rw [map_sum]
    _ = ∑ g : G, U (h * g) x := by
      apply Finset.sum_congr rfl
      intro g _
      exact hmul h g x
    _ = ∑ g : G, U g x := by
      exact Equiv.sum_comp (leftShift h) (fun g => U g x)

theorem average_invariant
    (U : G → V →ₗ[K] V)
    (hmul : ∀ h g x, U h (U g x) = U (h * g) x)
    (h : G) (x : V) :
    U h (average U x) = average U x := by
  unfold average
  rw [map_smul, finite_sum_fixed U hmul h x]

theorem average_fixes
    (U : G → V →ₗ[K] V)
    (hcard : (Fintype.card G : K) ≠ 0)
    (x : V) (hx : ∀ g, U g x = x) :
    average U x = x := by
  have hsum : (∑ g : G, U g x) = (Fintype.card G : K) • x := by
    calc
      (∑ g : G, U g x) = ∑ _g : G, (1 : K) • x := by
        simp only [hx, one_smul]
      _ = (∑ _g : G, (1 : K)) • x := by rw [Finset.sum_smul]
      _ = (Fintype.card G : K) • x := by simp
  unfold average
  rw [hsum, smul_smul, inv_mul_cancel hcard, one_smul]

theorem average_idempotent
    (U : G → V →ₗ[K] V)
    (hmul : ∀ h g x, U h (U g x) = U (h * g) x)
    (hcard : (Fintype.card G : K) ≠ 0) (x : V) :
    average U (average U x) = average U x := by
  exact average_fixes U hcard (average U x) (fun h => average_invariant U hmul h x)

theorem average_eq_self_iff_invariant
    (U : G → V →ₗ[K] V)
    (hmul : ∀ h g x, U h (U g x) = U (h * g) x)
    (hcard : (Fintype.card G : K) ≠ 0) (x : V) :
    average U x = x ↔ ∀ g, U g x = x := by
  constructor
  · intro hx g
    have hg := average_invariant U hmul g x
    rw [hx] at hg
    exact hg
  · exact average_fixes U hcard x

#print axioms finite_sum_fixed
#print axioms average_invariant
#print axioms average_fixes
#print axioms average_idempotent
#print axioms average_eq_self_iff_invariant

end UCFH.Wave29
