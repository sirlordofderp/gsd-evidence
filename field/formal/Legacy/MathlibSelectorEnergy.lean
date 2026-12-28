import MathlibSelector

open scoped BigOperators

namespace UCFH.Wave43

universe u v w
variable {G : Type u} {I : Type v} {K : Type w}
variable [Group G] [Fintype G] [Fintype I] [DecidableEq I]
variable [Fintype K]

open UCFH.Wave40 UCFH.Wave41 UCFH.Wave42

theorem mean_apply (χ : G → ℚ) (z : G → K → ℚ) (k : K) :
    meanCoeff χ z k = dot uniform (fun g => z g k) χ := by
  unfold meanCoeff UCFH.Wave34.coeff dot uniform
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem nested_dot (a b : G → ℚ) (e : G × G → ℚ) :
    dot uniform (fun h => dot uniform (fun x => e (h,x)) b) a =
      dot productWeight e (fun t => a t.1 * b t.2) := by
  unfold dot productWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem selector_defect_energy
    (χ : I → G → ℚ) (z : G → K → ℚ)
    (T : G → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (b : G → K → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hbal : ∀ i, (∑ x : G, χ i x) = 0)
    (hsq : ∀ i g, χ i g * χ i g = 1)
    (hne : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) :
    (∑ ij : I × I, ∑ k : K,
      ((meanCoeff (χ ij.1) (fun h => T h (meanCoeff (χ ij.2) z)) -
        (if ij.1 = ij.2 then 1 else 0 : ℚ) • meanCoeff (χ ij.2) z) k)^2) ≤
      ∑ k : K, dot productWeight (fun t => residual z T b t.1 t.2 k)
        (fun t => residual z T b t.1 t.2 k) := by
  have he (ij : I × I) (k : K) :
      ((meanCoeff (χ ij.1) (fun h => T h (meanCoeff (χ ij.2) z)) -
        (if ij.1 = ij.2 then 1 else 0 : ℚ) • meanCoeff (χ ij.2) z) k)^2 =
      (dot productWeight (fun t => residual z T b t.1 t.2 k) (productProbe χ ij))^2 := by
    rw [selector_defect χ z T b hmul hbal hsq hne]
    simp only [Pi.neg_apply, neg_sq, mean_apply]
    exact congrArg (fun q : ℚ => q^2) (nested_dot (χ ij.1) (χ ij.2) (fun t : G × G => residual z T b t.1 t.2 k))
  simp only [he]
  exact double_fourier_residual_energy χ
    (fun t => residual z T b t.1 t.2) hmul hsq hne

#print axioms mean_apply
#print axioms nested_dot
#print axioms selector_defect_energy

end UCFH.Wave43
