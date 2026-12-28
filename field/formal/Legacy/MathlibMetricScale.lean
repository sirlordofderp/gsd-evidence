import MathlibCubeCompleteness
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace UCFH.Wave59

open UCFH.Wave36 UCFH.Wave40 UCFH.Wave41

universe u v
variable {G : Type u} {K : Type v}
variable [Group G] [Fintype G] [Fintype K]

def codeEnergy (z : G → K → ℚ) : ℚ :=
  ∑ k : K, dot uniform (fun x => z x k) (fun x => z x k)

theorem energy_scaling (z : G → K → ℚ) (c : ℚ) :
    codeEnergy (fun x => c • z x) = c^2 * codeEnergy z := by
  unfold codeEnergy UCFH.Wave40.dot
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem scale_affine_contract (n : ℕ)
    (z : Bits n → K → ℚ) (T : Bits n → (K → ℚ) →ₗ[ℚ] (K → ℚ))
    (b : Bits n → K → ℚ)
    (L : NonzeroParity n → (K → ℚ) →ₗ[ℚ] ℚ) (β : NonzeroParity n → ℚ)
    (exact_update : ∀ h x, z (h + x) = T h (z x) + b h)
    (c : ℚ) (hc : c ≠ 0) :
    (∀ h x, c • z (h + x) = T h (c • z x) + c • b h) ∧
    (∀ a x, (c⁻¹ • L a) (c • z x) + β a = L a (z x) + β a) := by
  constructor
  · intro h x
    rw [exact_update, smul_add, map_smul]
  · intro a x
    rw [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel hc, one_smul]

theorem half_scale_improves (z : G → K → ℚ) (hp : 0 < codeEnergy z) :
    codeEnergy (fun x => (1/2 : ℚ) • z x) < codeEnergy z := by
  rw [energy_scaling]
  have hh : ((1/2 : ℚ)^2) < 1 := by norm_num
  simpa only [one_mul] using (mul_lt_mul_of_pos_right hh hp)

#print axioms energy_scaling
#print axioms scale_affine_contract
#print axioms half_scale_improves

end UCFH.Wave59
