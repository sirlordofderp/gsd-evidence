import MathlibOrthogonalBessel
import MathlibSelectorRank

open scoped BigOperators

namespace UCFH.Wave47

open UCFH.Wave40 UCFH.Wave44

universe u v w
variable {I : Type u} {K : Type v} {J : Type w}
variable [Fintype I] [DecidableEq I] [Fintype K] [Fintype J] [DecidableEq J]

theorem orthogonal_relations_defect_energy
    (P : I → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (v : I → K → ℚ)
    (c : J → I → ℚ) (gap : ℚ)
    (target : ∀ i, gap ≤ ∑ k : K, (v i k)^2)
    (rel : ∀ j, (∑ i : I, c j i • v i) = 0)
    (cpos : ∀ j, 0 < dot (fun _ => 1) (c j) (c j))
    (corth : ∀ a b, a ≠ b → dot (fun _ => 1) (c a) (c b) = 0) :
    (Fintype.card J : ℚ) * gap ≤
      ∑ ij : I × I, ∑ k : K, (defect P v ij.1 ij.2 k)^2 := by
  let n : J → ℚ := fun j => dot (fun _ => 1) (c j) (c j)
  let d : I → K → I → ℚ := fun i k l => defect P v i l k
  have hnorm (j : J) : n j = ∑ i : I, (c j i)^2 := by
    simp only [n, dot, one_mul, pow_two]
  have hrow (j : J) (i : I) (k : K) :
      dot (fun _ => 1) (d i k) (c j) = -(c j i * v i k) := by
    have h0 : (∑ l : I, c j l * P i (v l) k) = 0 := by
      have h := congrArg (fun x : K → ℚ => P i x k) (rel j)
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_zero, Pi.zero_apply] using h
    have hdiag :
        (∑ l : I, c j l * ((if i = l then 1 else 0 : ℚ) * v l k)) =
          c j i * v i k := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    change (∑ l : I, 1 * defect P v i l k * c j l) = _
    calc
      _ = ∑ l : I, c j l * defect P v i l k := by
        apply Finset.sum_congr rfl
        intro l _
        rw [one_mul, mul_comm]
      _ = _ := by
        simp only [defect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, h0, hdiag, zero_sub]
  have hb (i : I) (k : K) :
      (∑ j : J, (c j i * v i k)^2 / n j) ≤ ∑ l : I, (d i k l)^2 := by
    have h := UCFH.Wave46.orthogonal_bessel (fun _ => (1 : ℚ)) (d i k) c
      (fun _ => zero_le_one) cpos corth
    simp only [hrow, neg_sq] at h
    simpa only [n, dot, one_mul, pow_two] using h
  have hone (j : J) : gap ≤ ∑ i : I, ∑ k : K, (c j i * v i k)^2 / n j := by
    calc
      gap = (n j * gap) / n j := by
        apply (eq_div_iff (ne_of_gt (cpos j))).mpr
        ring
      _ ≤ (∑ i : I, (c j i)^2 * ∑ k : K, (v i k)^2) / n j := by
        apply div_le_div_of_nonneg_right _ (le_of_lt (cpos j))
        rw [hnorm, Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (target i) (sq_nonneg _))
      _ = _ := by
        simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_pow]
  calc
    _ = ∑ _j : J, gap := by simp [nsmul_eq_mul]
    _ ≤ ∑ j : J, ∑ i : I, ∑ k : K, (c j i * v i k)^2 / n j :=
      Finset.sum_le_sum (fun j _ => hone j)
    _ = ∑ i : I, ∑ k : K, ∑ j : J, (c j i * v i k)^2 / n j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ i : I, ∑ k : K, ∑ l : I, (d i k l)^2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hb i k))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

#print axioms orthogonal_relations_defect_energy

end UCFH.Wave47
