import MathlibEigen
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave54

universe u v
variable {I : Type u} {E : Type v}
variable [Fintype I] [AddCommGroup E] [Module ℚ E]

def synthesis (v : I → E) : (I → ℚ) →ₗ[ℚ] E where
  toFun := fun c => ∑ i : I, c i • v i
  map_add' := by
    intro c d
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem synthesis_injective (v : I → E) (ind : LinearIndependent ℚ v) :
    Function.Injective (synthesis v) := by
  classical
  intro x y hxy
  have hz : synthesis v (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have him := Fintype.linearIndependent_iff.mp ind (x - y) hz
  funext i
  exact sub_eq_zero.mp (him i)

theorem synthesis_bijective [FiniteDimensional ℚ E] (v : I → E)
    (ind : LinearIndependent ℚ v) (minimal : finrank ℚ E = Fintype.card I) :
    Function.Bijective (synthesis v) := by
  have hinj := synthesis_injective v ind
  have hr : finrank ℚ (I → ℚ) = finrank ℚ E := by
    rw [minimal]
    simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hinj⟩

noncomputable def synthesisEquiv [FiniteDimensional ℚ E] (v : I → E)
    (ind : LinearIndependent ℚ v) (minimal : finrank ℚ E = Fintype.card I) :
    (I → ℚ) ≃ₗ[ℚ] E :=
  LinearEquiv.ofBijective (synthesis v) (synthesis_bijective v ind minimal)

theorem intertwines_on_coordinates (v : I → E)
    (T : E →ₗ[ℚ] E) (f : I → ℚ)
    (eig : ∀ i, T (v i) = f i • v i) (x : I → ℚ) :
    T (synthesis v x) = synthesis v (fun i => f i * x i) := by
  change T (∑ i : I, x i • v i) = ∑ i : I, (f i * x i) • v i
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, eig, smul_smul, mul_comm (x i) (f i)]

#print axioms synthesis_bijective
#print axioms synthesisEquiv
#print axioms intertwines_on_coordinates

end UCFH.Wave54
