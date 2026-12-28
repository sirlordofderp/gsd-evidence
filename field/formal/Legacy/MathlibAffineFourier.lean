import MathlibCharacters
import MathlibEigen

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave34

universe u v w
variable {E : Type u} {G : Type v} {I : Type w}
variable [AddCommGroup E] [Module ℚ E] [Group G] [Fintype G]

def coeff (χ : G → ℚ) (z : G → E) : E :=
  ∑ g : G, χ g • z g

theorem affine_fourier_eigen
    (χ : G → ℚ) (z : G → E) (T : G → E →ₗ[ℚ] E) (b : G → E)
    (hmul : UCFH.Wave31.Multiplicative χ)
    (hbal : (∑ g : G, χ g) = 0)
    (heq : ∀ h g, z (h⁻¹ * g) = T h (z g) + b h)
    (h : G) :
    T h (coeff χ z) = χ h • coeff χ z := by
  calc
    T h (coeff χ z) = ∑ g : G, χ g • T h (z g) := by
      unfold coeff
      simp only [map_sum, map_smul]
    _ = (∑ g : G, χ g • T h (z g)) + (∑ g : G, χ g) • b h := by
      rw [hbal, zero_smul, add_zero]
    _ = ∑ g : G, χ g • (T h (z g) + b h) := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      exact (smul_add (χ g) (T h (z g)) (b h)).symm
    _ = ∑ g : G, χ g • z (h⁻¹ * g) := by
      simp only [heq]
    _ = ∑ g : G, χ (h * g) • z g := by
      have hs := Equiv.sum_comp (UCFH.Wave31.shiftLeft h)
        (fun g : G => χ g • z (h⁻¹ * g))
      change (∑ g : G, χ (h * g) • z (h⁻¹ * (h * g))) =
        (∑ g : G, χ g • z (h⁻¹ * g)) at hs
      simpa [← mul_assoc] using hs.symm
    _ = χ h • coeff χ z := by
      unfold coeff
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [hmul h g, smul_smul]

theorem affine_character_dimension [Fintype I] [FiniteDimensional ℚ E]
    (χ : I → G → ℚ) (z : G → E) (T : G → E →ₗ[ℚ] E) (b : G → E)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hnz : ∀ i g, χ i g ≠ 0)
    (hdistinct : ∀ i j, i ≠ j → ∃ h, χ i h ≠ χ j h)
    (hcard : (Fintype.card G : ℚ) ≠ 0)
    (hbal : ∀ i, (∑ g : G, χ i g) = 0)
    (heq : ∀ h g, z (h⁻¹ * g) = T h (z g) + b h)
    (hcoeff : ∀ i, coeff (χ i) z ≠ 0) :
    Fintype.card I ≤ finrank ℚ E := by
  exact UCFH.Wave32.character_eigenvector_dimension T (fun i => coeff (χ i) z)
    χ hmul hnz hdistinct hcard
    (fun h i => affine_fourier_eigen (χ i) z T b (hmul i) (hbal i) heq h) hcoeff

#print axioms affine_fourier_eigen
#print axioms affine_character_dimension

end UCFH.Wave34
