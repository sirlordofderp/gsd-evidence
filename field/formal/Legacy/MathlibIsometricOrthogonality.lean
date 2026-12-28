import MathlibCalibratedEnergy

open scoped BigOperators

namespace UCFH.Wave63

open UCFH.Wave40

universe u v w
variable {G : Type u} {I : Type v} {K : Type w} [Fintype K]

def coordDot (x y : K → ℚ) : ℚ := dot (fun _ => 1) x y

theorem coordDot_smul (a b : ℚ) (x y : K → ℚ) :
    coordDot (a • x) (b • y) = (a * b) * coordDot x y := by
  unfold coordDot dot
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem distinct_signs_multiply_negative_one (a b : ℚ)
    (sa : a * a = 1) (sb : b * b = 1) (hne : a ≠ b) : a * b = -1 := by
  have ht : (a - b) * (a * b + 1) = 0 := by
    calc
      (a - b) * (a * b + 1) = (a * a) * b - a * (b * b) + a - b := by ring
      _ = 0 := by rw [sa, sb]; ring
  have hs := (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hne)
  linarith only [hs]

theorem preserved_dot_forces_orthogonality (χ : I → G → ℚ)
    (T : G → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (v : I → K → ℚ)
    (isometry : ∀ h x y, coordDot (T h x) (T h y) = coordDot x y)
    (eig : ∀ h i, T h (v i) = χ i h • v i)
    (square : ∀ i h, χ i h * χ i h = 1)
    (distinct : ∀ i j, i ≠ j → ∃ h, χ i h ≠ χ j h)
    (i j : I) (hij : i ≠ j) : coordDot (v i) (v j) = 0 := by
  obtain ⟨h, hne⟩ := distinct i j hij
  have hh := isometry h (v i) (v j)
  rw [eig h i, eig h j, coordDot_smul,
    distinct_signs_multiply_negative_one _ _ (square i h) (square j h) hne] at hh
  linarith only [hh]

#print axioms coordDot_smul
#print axioms preserved_dot_forces_orthogonality

end UCFH.Wave63
