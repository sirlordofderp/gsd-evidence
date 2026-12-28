import MathlibProductBessel
import MathlibAffineFourier

open scoped BigOperators

namespace UCFH.Wave42

universe u v w
variable {E : Type u} {G : Type v} {I : Type w}
variable [AddCommGroup E] [Module ℚ E] [Group G] [Fintype G]
variable [Fintype I] [DecidableEq I]

def meanCoeff (χ : G → ℚ) (z : G → E) : E :=
  (Fintype.card G : ℚ)⁻¹ • UCFH.Wave34.coeff χ z

def residual (z : G → E) (T : G → E →ₗ[ℚ] E) (b : G → E) (h x : G) : E :=
  z (h⁻¹ * x) - (T h (z x) + b h)

theorem weighted_pullback (χ : G → ℚ) (z : G → E)
    (hmul : UCFH.Wave31.Multiplicative χ) (h : G) :
    UCFH.Wave34.coeff χ (fun x => z (h⁻¹ * x)) =
      χ h • UCFH.Wave34.coeff χ z := by
  unfold UCFH.Wave34.coeff
  calc
    (∑ g : G, χ g • z (h⁻¹ * g)) = ∑ g : G, χ (h * g) • z g := by
      have hs := Equiv.sum_comp (UCFH.Wave31.shiftLeft h)
        (fun g : G => χ g • z (h⁻¹ * g))
      change (∑ g : G, χ (h * g) • z (h⁻¹ * (h * g))) =
        (∑ g : G, χ g • z (h⁻¹ * g)) at hs
      simpa [← mul_assoc] using hs.symm
    _ = χ h • ∑ g : G, χ g • z g := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [hmul h g, smul_smul]

theorem mean_residual_row (χ : G → ℚ) (z : G → E)
    (T : G → E →ₗ[ℚ] E) (b : G → E)
    (hmul : UCFH.Wave31.Multiplicative χ)
    (hbal : (∑ x : G, χ x) = 0) (h : G) :
    meanCoeff χ (residual z T b h) =
      χ h • meanCoeff χ z - T h (meanCoeff χ z) := by
  have hraw : UCFH.Wave34.coeff χ (residual z T b h) =
      χ h • UCFH.Wave34.coeff χ z - T h (UCFH.Wave34.coeff χ z) := by
    unfold residual
    simp only [UCFH.Wave34.coeff, smul_sub, smul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul,
      hbal, zero_smul, add_zero, map_sum, map_smul]
    exact congrArg (fun v => v - ∑ x : G, χ x • T h (z x))
      (weighted_pullback χ z hmul h)
  unfold meanCoeff
  rw [hraw, smul_sub, map_smul, smul_comm ((Fintype.card G : ℚ)⁻¹) (χ h)]

theorem selector_defect (χ : I → G → ℚ) (z : G → E)
    (T : G → E →ₗ[ℚ] E) (b : G → E)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hbal : ∀ i, (∑ x : G, χ i x) = 0)
    (hsq : ∀ i g, χ i g * χ i g = 1)
    (hne : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) (i j : I) :
    meanCoeff (χ i) (fun h => T h (meanCoeff (χ j) z)) -
        (if i = j then 1 else 0 : ℚ) • meanCoeff (χ j) z =
      -meanCoeff (χ i) (fun h => meanCoeff (χ j) (residual z T b h)) := by
  let v := meanCoeff (χ j) z
  have hrow (h : G) :
      meanCoeff (χ j) (residual z T b h) = χ j h • v - T h v :=
    mean_residual_row (χ j) z T b (hmul j) (hbal j) h
  have horth : (Fintype.card G : ℚ)⁻¹ * (∑ h : G, χ i h * χ j h) =
      if i = j then 1 else 0 := by
    calc
      _ = UCFH.Wave40.dot UCFH.Wave41.uniform (χ i) (χ j) := by
        rw [Finset.mul_sum]
        unfold UCFH.Wave40.dot UCFH.Wave41.uniform
        apply Finset.sum_congr rfl
        intro h _
        ring
      _ = _ := UCFH.Wave41.sign_orthogonality χ hmul hsq hne i j
  simp_rw [hrow]
  change (Fintype.card G : ℚ)⁻¹ • (∑ h : G, χ i h • T h v) -
      (if i = j then 1 else 0 : ℚ) • v =
    -((Fintype.card G : ℚ)⁻¹ •
      (∑ h : G, χ i h • (χ j h • v - T h v)))
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib,
    ← Finset.sum_smul, horth, neg_sub]

#print axioms weighted_pullback
#print axioms mean_residual_row
#print axioms selector_defect

end UCFH.Wave42
