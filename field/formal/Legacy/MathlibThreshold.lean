import MathlibCharacters
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace UCFH.Wave33Threshold

universe u v
variable {E : Type u} {I : Type v}
variable [AddCommGroup E] [Module ℚ E] [Fintype I]

def coefficient (w : I → ℚ) (z : I → E) : E :=
  ∑ i : I, w i • z i

theorem affine_score_weighted
    (w : I → ℚ) (z : I → E) (L : E →ₗ[ℚ] ℚ) (bias : ℚ) :
    (∑ i : I, w i * (L (z i) + bias)) =
      L (coefficient w z) + (∑ i : I, w i) * bias := by
  unfold coefficient
  rw [map_sum, Finset.sum_mul]
  simp only [mul_add, map_smul, smul_eq_mul, Finset.sum_add_distrib]

theorem balanced_coefficient_nonzero
    (w : I → ℚ) (z : I → E) (L : E →ₗ[ℚ] ℚ) (bias : ℚ)
    (balance : (∑ i : I, w i) = 0)
    (weak : ∀ i, 0 ≤ w i * (L (z i) + bias))
    (strict : ∃ i, 0 < w i * (L (z i) + bias)) :
    coefficient w z ≠ 0 := by
  obtain ⟨j, hj⟩ := strict
  have hp : 0 < ∑ i : I, w i * (L (z i) + bias) := by
    apply Finset.sum_pos'
    · intro i _
      exact weak i
    · exact ⟨j, Finset.mem_univ j, hj⟩
  intro hz
  rw [affine_score_weighted w z L bias, balance, zero_mul, add_zero, hz, map_zero] at hp
  exact (lt_irrefl (0 : ℚ)) hp

theorem strict_threshold_coefficient_nonzero
    (w : I → ℚ) (z : I → E) (L : E →ₗ[ℚ] ℚ) (bias : ℚ)
    (balance : (∑ i : I, w i) = 0)
    (point : I) (strict : ∀ i, 0 < w i * (L (z i) + bias)) :
    coefficient w z ≠ 0 :=
  balanced_coefficient_nonzero w z L bias balance
    (fun i => le_of_lt (strict i)) ⟨point, strict point⟩

theorem strict_character_threshold_coefficient_nonzero
    {G : Type v} [Group G] [Fintype G]
    (χ : G → ℚ) (z : G → E) (L : E →ₗ[ℚ] ℚ) (bias : ℚ)
    (hmul : UCFH.Wave31.Multiplicative χ)
    (h : G) (hne : χ h ≠ 1)
    (strict : ∀ g, 0 < χ g * (L (z g) + bias)) :
    coefficient χ z ≠ 0 :=
  strict_threshold_coefficient_nonzero χ z L bias
    (UCFH.Wave31.nontrivial_character_sum_zero χ hmul h hne) h strict

#print axioms affine_score_weighted
#print axioms balanced_coefficient_nonzero
#print axioms strict_threshold_coefficient_nonzero
#print axioms strict_character_threshold_coefficient_nonzero

end UCFH.Wave33Threshold
