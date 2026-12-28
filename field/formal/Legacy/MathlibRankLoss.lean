import MathlibOrthogonalFamily
import MathlibOrthogonalKernel

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave50

open UCFH.Wave42 UCFH.Wave44 UCFH.Wave48

universe u v w
variable {G : Type u} {I : Type v} {K : Type w}
variable [Fintype I] [DecidableEq I] [Fintype K]

def combination (v : I → K → ℚ) : (I → ℚ) →ₗ[ℚ] (K → ℚ) where
  toFun := fun c => ∑ i : I, c i • v i
  map_add' := by
    intro c d
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem true_nullity_defect_energy
    (P : I → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (v : I → K → ℚ) (gap : ℚ)
    (target : ∀ i, gap ≤ ∑ k : K, (v i k)^2) :
    ((Fintype.card I - finrank ℚ ↥(LinearMap.range (combination v)) : ℕ) : ℚ) * gap ≤
      ∑ ij : I × I, ∑ k : K, (defect P v ij.1 ij.2 k)^2 := by
  let C := combination v
  have hr := C.finrank_range_add_finrank_ker
  have hd : finrank ℚ (I → ℚ) = Fintype.card I := by simp
  rw [hd] at hr
  have hk : finrank ℚ ↥(LinearMap.ker C) = Fintype.card I - finrank ℚ ↥(LinearMap.range C) := by omega
  have he : Function.Injective (LinearMap.ker C).subtype := fun _ _ h => Subtype.ext h
  obtain ⟨q, qp, qo⟩ :=
    UCFH.Wave49.orthogonal_family_of_dim (finrank ℚ ↥(LinearMap.ker C)) ↥(LinearMap.ker C) (LinearMap.ker C).subtype he rfl
  have h := UCFH.Wave47.orthogonal_relations_defect_energy P v
    (fun j => (q j).1) gap target
    (fun j => by exact LinearMap.mem_ker.mp (q j).2) qp qo
  simpa only [Fintype.card_fin, hk] using h

variable [Group G] [Fintype G]

theorem approximate_affine_rank_loss
    (χ : I → G → ℚ) (z : G → K → ℚ)
    (T : G → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (b : G → K → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hbal : ∀ i, (∑ x : G, χ i x) = 0)
    (hsq : ∀ i g, χ i g * χ i g = 1)
    (hne : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) (gap : ℚ)
    (target : ∀ i, gap ≤ ∑ k : K, (meanCoeff (χ i) z k)^2) :
    ((Fintype.card I - finrank ℚ ↥(LinearMap.range (combination (fun i => meanCoeff (χ i) z))) : ℕ) : ℚ) *
      gap ≤ ∑ k : K, UCFH.Wave40.dot UCFH.Wave41.productWeight
        (fun t => residual z T b t.1 t.2 k) (fun t => residual z T b t.1 t.2 k) := by
  have hP (i : I) (w : K → ℚ) :
      avgSelector (χ i) T w = meanCoeff (χ i) (fun h => T h w) := by
    simp [avgSelector, meanCoeff, UCFH.Wave34.coeff,
      LinearMap.sum_apply, LinearMap.smul_apply]
  have h := true_nullity_defect_energy (fun i => avgSelector (χ i) T)
    (fun i => meanCoeff (χ i) z) gap target
  have he := UCFH.Wave43.selector_defect_energy χ z T b hmul hbal hsq hne
  unfold defect at h
  simp only [hP] at h
  exact h.trans he

#print axioms true_nullity_defect_energy
#print axioms approximate_affine_rank_loss

end UCFH.Wave50
