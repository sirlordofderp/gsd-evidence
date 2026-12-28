import MathlibWalsh
import MathlibThreshold
import MathlibAffineFourier
import MathlibEigen

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave35

universe u v w
variable {V : Type u} {E : Type v} {I : Type w}
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype (Multiplicative V)]
variable [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E] [Fintype I]

theorem boolean_affine_threshold_dimension
    (ell : I → V →ₗ[ZMod 2] ZMod 2)
    (distinct : Function.Injective ell) (nonzero : ∀ i, ell i ≠ 0)
    (encode : V → E) (T : V → E →ₗ[ℚ] E) (offset : V → E)
    (reader : I → E →ₗ[ℚ] ℚ) (bias : I → ℚ)
    (equivariant : ∀ h x : V, encode (-h + x) = T h (encode x) + offset h)
    (strict : ∀ i x,
      0 < UCFH.Wave33.walsh (ell i) x * (reader i (encode x) + bias i)) :
    Fintype.card I ≤ finrank ℚ E := by
  let χ : I → Multiplicative V → ℚ := fun i => UCFH.Wave33.walshChar (ell i)
  let z : Multiplicative V → E := fun x => encode (Multiplicative.toAdd x)
  let action : Multiplicative V → E →ₗ[ℚ] E := fun h => T (Multiplicative.toAdd h)
  let b : Multiplicative V → E := fun h => offset (Multiplicative.toAdd h)
  have hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i) :=
    fun i => UCFH.Wave33.walshChar_multiplicative (ell i)
  have hnz : ∀ i g, χ i g ≠ 0 :=
    fun i g => UCFH.Wave33.walsh_nonzero (ell i) (Multiplicative.toAdd g)
  have hdistinct : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g := by
    intro i j hij
    obtain ⟨x, hx⟩ := UCFH.Wave33.distinct_walsh_has_witness
      (ell i) (ell j) (fun heq => hij (distinct heq))
    exact ⟨Multiplicative.ofAdd x, hx⟩
  have hnontriv : ∀ i, ∃ g, χ i g ≠ 1 := by
    intro i
    obtain ⟨x, hx⟩ := UCFH.Wave33.distinct_walsh_has_witness
      (ell i) (0 : V →ₗ[ZMod 2] ZMod 2) (nonzero i)
    have hzero : UCFH.Wave33.walsh (0 : V →ₗ[ZMod 2] ZMod 2) x = 1 := by
      simp [UCFH.Wave33.walsh, UCFH.Wave33.boolSign]
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    change UCFH.Wave33.walsh (ell i) x ≠ 1
    simpa only [hzero] using hx
  have hbal : ∀ i, (∑ g : Multiplicative V, χ i g) = 0 := by
    intro i
    obtain ⟨g, hg⟩ := hnontriv i
    exact UCFH.Wave31.nontrivial_character_sum_zero (χ i) (hmul i) g hg
  have hcard : (Fintype.card (Multiplicative V) : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card (Multiplicative V) := Fintype.card_pos
    exact_mod_cast Nat.ne_of_gt hpos
  have heq : ∀ h g, z (h⁻¹ * g) = action h (z g) + b h := by
    intro h g
    change encode (-Multiplicative.toAdd h + Multiplicative.toAdd g) =
      T (Multiplicative.toAdd h) (encode (Multiplicative.toAdd g)) +
        offset (Multiplicative.toAdd h)
    exact equivariant _ _
  have hcoeff : ∀ i, UCFH.Wave34.coeff (χ i) z ≠ 0 := by
    intro i
    exact UCFH.Wave33Threshold.strict_threshold_coefficient_nonzero
      (χ i) z (reader i) (bias i) (hbal i) (1 : Multiplicative V)
      (fun g => strict i (Multiplicative.toAdd g))
  exact UCFH.Wave34.affine_character_dimension χ z action b hmul hnz hdistinct hcard hbal heq hcoeff

#print axioms boolean_affine_threshold_dimension

end UCFH.Wave35
