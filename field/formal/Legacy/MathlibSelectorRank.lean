import MathlibSelectorEnergy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave44

universe u v w
variable {G : Type u} {I : Type v} {K : Type w}
variable [Fintype I] [DecidableEq I] [Fintype K]

def defect (P : I → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (v : I → K → ℚ)
    (i j : I) : K → ℚ :=
  P i (v j) - (if i = j then 1 else 0 : ℚ) • v j

theorem selector_gap_independent
    (P : I → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (v : I → K → ℚ) (gap : ℚ)
    (target : ∀ i, gap ≤ ∑ k : K, (v i k)^2)
    (err : (∑ ij : I × I, ∑ k : K, (defect P v ij.1 ij.2 k)^2) < gap) :
    LinearIndependent ℚ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i₀
  by_contra hzero
  let C : ℚ := ∑ i : I, (c i)^2
  let D : ℚ := ∑ ij : I × I, ∑ k : K, (defect P v ij.1 ij.2 k)^2
  have hcpos : 0 < C := by
    apply Finset.sum_pos'
    · intro i _
      exact sq_nonneg _
    · exact ⟨i₀, Finset.mem_univ i₀, by nlinarith [sq_pos_of_ne_zero hzero]⟩
  have hrow (i : I) (k : K) :
      (∑ j : I, c j * defect P v i j k) = -(c i * v i k) := by
    have h0 : (∑ j : I, c j * P i (v j) k) = 0 := by
      have h := congrArg (fun x : K → ℚ => P i x k) hc
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_zero, Pi.zero_apply] using h
    have hdiag :
        (∑ j : I, c j * ((if i = j then 1 else 0 : ℚ) * v j k)) =
          c i * v i k := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    unfold defect
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, h0, hdiag, zero_sub]
  have hcs (i : I) (k : K) :
      (c i * v i k)^2 ≤ C * ∑ j : I, (defect P v i j k)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun j => defect P v i j k)
    rw [hrow i k, neg_sq] at h
    exact h
  have hD :
      (∑ i : I, ∑ k : K, ∑ j : I, (defect P v i j k)^2) = D := by
    change _ = ∑ ij : I × I, ∑ k : K, (defect P v ij.1 ij.2 k)^2
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have hmain : C * gap ≤ C * D := by
    calc
      C * gap = ∑ i : I, (c i)^2 * gap := by change (∑ i : I, (c i)^2) * gap = _; rw [Finset.sum_mul]
      _ ≤ ∑ i : I, (c i)^2 * ∑ k : K, (v i k)^2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (target i) (sq_nonneg _))
      _ = ∑ i : I, ∑ k : K, (c i * v i k)^2 := by
        simp only [Finset.mul_sum, mul_pow]
      _ ≤ ∑ i : I, ∑ k : K, C * ∑ j : I, (defect P v i j k)^2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hcs i k))
      _ = C * D := by rw [← hD]; simp only [Finset.mul_sum]
  exact (not_lt_of_ge hmain) (mul_lt_mul_of_pos_left err hcpos)

variable [Group G] [Fintype G]

def avgSelector (χ : G → ℚ) (T : G → (K → ℚ) →ₗ[ℚ] (K → ℚ)) :
    (K → ℚ) →ₗ[ℚ] (K → ℚ) :=
  (Fintype.card G : ℚ)⁻¹ • ∑ h : G, χ h • T h

theorem approximate_affine_dimension
    (χ : I → G → ℚ) (z : G → K → ℚ)
    (T : G → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (b : G → K → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hbal : ∀ i, (∑ x : G, χ i x) = 0)
    (hsq : ∀ i g, χ i g * χ i g = 1)
    (hne : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) (gap : ℚ)
    (target : ∀ i, gap ≤ ∑ k : K, (UCFH.Wave42.meanCoeff (χ i) z k)^2)
    (err : (∑ k : K, UCFH.Wave40.dot UCFH.Wave41.productWeight
       (fun t => UCFH.Wave42.residual z T b t.1 t.2 k)
       (fun t => UCFH.Wave42.residual z T b t.1 t.2 k)) < gap) :
    Fintype.card I ≤ finrank ℚ (K → ℚ) := by
  have henergy := UCFH.Wave43.selector_defect_energy χ z T b hmul hbal hsq hne
  have hP (i : I) (w : K → ℚ) :
      avgSelector (χ i) T w = UCFH.Wave42.meanCoeff (χ i) (fun h => T h w) := by
    simp [avgSelector, UCFH.Wave42.meanCoeff, UCFH.Wave34.coeff,
      LinearMap.sum_apply, LinearMap.smul_apply]
  have hD :
      (∑ ij : I × I, ∑ k : K, (defect (fun i => avgSelector (χ i) T)
        (fun i => UCFH.Wave42.meanCoeff (χ i) z) ij.1 ij.2 k)^2) < gap := by
    unfold defect
    simp only [hP]
    exact henergy.trans_lt err
  exact (selector_gap_independent (fun i => avgSelector (χ i) T)
    (fun i => UCFH.Wave42.meanCoeff (χ i) z) gap target hD).fintype_card_le_finrank

#print axioms selector_gap_independent
#print axioms approximate_affine_dimension

end UCFH.Wave44
