import MathlibIsometricOrthogonality

open scoped BigOperators

namespace UCFH.Wave64

open UCFH.Wave63

universe u v w
variable {G : Type u} {I : Type v} {K : Type w}
variable [Fintype I] [DecidableEq I] [Fintype K]

theorem termwise_of_sum_eq (lower actual : I → ℚ)
    (h : ∀ i, lower i ≤ actual i)
    (hs : (∑ i : I, actual i) = ∑ i : I, lower i) :
    ∀ i, actual i = lower i := by
  intro i
  by_contra hne
  have hlt := lt_of_le_of_ne (h i) (Ne.symm hne)
  have hp : 0 < ∑ j : I, (actual j - lower j) := by
    apply Finset.sum_pos'
    · intro j _
      exact sub_nonneg.mpr (h j)
    · exact ⟨i, Finset.mem_univ i, sub_pos.mpr hlt⟩
  rw [Finset.sum_sub_distrib, hs, sub_self] at hp
  exact (lt_irrefl (0 : ℚ)) hp

theorem fixed_gram_at_calibrated_minimum (χ : I → G → ℚ)
    (T : G → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (v : I → K → ℚ)
    (γ Λ : I → ℚ)
    (isometry : ∀ h x y, coordDot (T h x) (T h y) = coordDot x y)
    (eig : ∀ h i, T h (v i) = χ i h • v i)
    (square : ∀ i h, χ i h * χ i h = 1)
    (distinct : ∀ i j, i ≠ j → ∃ h, χ i h ≠ χ j h)
    (calibrated : ∀ i, (γ i)^2 / (Λ i)^2 ≤ coordDot (v i) (v i))
    (minimum : (∑ i : I, coordDot (v i) (v i)) = ∑ i : I, (γ i)^2 / (Λ i)^2)
    (i j : I) :
    coordDot (v i) (v j) = if i = j then (γ i)^2 / (Λ i)^2 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    exact termwise_of_sum_eq _ _ calibrated minimum i
  · rw [if_neg h]
    exact preserved_dot_forces_orthogonality χ T v isometry eig square distinct i j h

#print axioms termwise_of_sum_eq
#print axioms fixed_gram_at_calibrated_minimum

end UCFH.Wave64
