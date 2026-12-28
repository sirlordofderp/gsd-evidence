import MathlibSelectorEnergy
import MathlibBooleanCube

open scoped BigOperators

namespace UCFH.Wave57

open UCFH.Wave36 UCFH.Wave33 UCFH.Wave40 UCFH.Wave41 UCFH.Wave42

universe u v w
variable {G : Type u} {I : Type v} {E : Type w}
variable [Group G] [Fintype G] [Fintype I] [DecidableEq I]
variable [AddCommGroup E] [Module ℚ E]

def axis (i : I) : I → ℚ := fun j => if i = j then 1 else 0

theorem recover_axis (χ : I → G → ℚ)
    (orth : ∀ i j, dot uniform (χ i) (χ j) = if i = j then 1 else 0)
    (i : I) :
    meanCoeff (χ i) (fun g j => χ j g) = axis i := by
  funext j
  rw [UCFH.Wave43.mean_apply]
  exact (dot_symmetric uniform (χ j) (χ i)).trans (orth i j)

theorem axis_expansion (v : I → ℚ) : (∑ i : I, v i • axis i) = v := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [axis]
  · intro i _ hij
    simp [axis, hij]
  · intro h
    exact (h (Finset.mem_univ j)).elim

theorem sign_linear_map_unique (χ : I → G → ℚ)
    (orth : ∀ i j, dot uniform (χ i) (χ j) = if i = j then 1 else 0)
    (A B : (I → ℚ) →ₗ[ℚ] E) (same : ∀ g, A (fun j => χ j g) = B (fun j => χ j g)) :
    A = B := by
  have ha (i : I) : A (axis i) = B (axis i) := by
    rw [← recover_axis χ orth i]
    simp only [meanCoeff, UCFH.Wave34.coeff, map_smul, map_sum, same]
  apply LinearMap.ext
  intro v
  conv_lhs => rw [← axis_expansion v]
  conv_rhs => rw [← axis_expansion v]
  simp only [map_sum, map_smul, ha]

theorem cube_linear_map_unique (n : ℕ)
    (A B : (NonzeroParity n → ℚ) →ₗ[ℚ] E)
    (same : ∀ x : Bits n, A (fun j => walsh (UCFH.Wave36.dot n j.1) x) =
      B (fun j => walsh (UCFH.Wave36.dot n j.1) x)) : A = B := by
  classical
  letI : Fintype (Multiplicative (Bits n)) := inferInstanceAs (Fintype (Bits n))
  let χ (i : NonzeroParity n) := walshChar (UCFH.Wave36.dot n i.1)
  apply sign_linear_map_unique χ ?_ A B (fun g => same (Multiplicative.toAdd g))
  apply sign_orthogonality χ (fun i => walshChar_multiplicative (UCFH.Wave36.dot n i.1))
  · intro i g
    exact boolean_sign_square (UCFH.Wave36.dot n i.1 (Multiplicative.toAdd g))
  · intro i j h
    obtain ⟨x, hx⟩ := distinct_walsh_has_witness (UCFH.Wave36.dot n i.1) (UCFH.Wave36.dot n j.1)
      (fun e => h (Subtype.ext (dot_injective n e)))
    exact ⟨Multiplicative.ofAdd x, hx⟩

#print axioms recover_axis
#print axioms sign_linear_map_unique
#print axioms cube_linear_map_unique

end UCFH.Wave57
