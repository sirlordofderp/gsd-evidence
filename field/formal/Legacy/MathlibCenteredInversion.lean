import MathlibSelector

open scoped BigOperators

namespace UCFH.Wave52

universe u v w
variable {X : Type u} {I : Type v} {E : Type w}
variable [Fintype X] [DecidableEq X] [Fintype I] [AddCommGroup E] [Module ℚ E]

def unsignedCoeff (χ : X → ℚ) (z : X → E) : E :=
  ∑ y : X, χ y • z y

theorem centered_inversion (χ : I → X → ℚ) (z : X → E)
    (nonzeroCard : (Fintype.card X : ℚ) ≠ 0)
    (complete : ∀ x y : X, (∑ i : I, χ i x * χ i y) =
      (if x = y then (Fintype.card X : ℚ) else 0) - 1)
    (centered : (∑ y : X, z y) = 0) (x : X) :
    (∑ i : I, χ i x • ((Fintype.card X : ℚ)⁻¹ • unsignedCoeff (χ i) z)) = z x := by
  let N : ℚ := Fintype.card X
  have hexpand :
      (∑ i : I, χ i x • (N⁻¹ • unsignedCoeff (χ i) z)) =
        N⁻¹ • ∑ y : X, (∑ i : I, χ i x * χ i y) • z y := by
    calc
      _ = N⁻¹ • ∑ i : I, ∑ y : X, (χ i x * χ i y) • z y := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_comm (χ i x) N⁻¹]
        congr 1
        unfold unsignedCoeff
        simp only [Finset.smul_sum, smul_smul]
      _ = _ := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_smul]
  have hdelta : (∑ y : X, (if x = y then N else 0) • z y) = N • z x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h
      exact (h (Finset.mem_univ x)).elim
  change (∑ i : I, χ i x • (N⁻¹ • unsignedCoeff (χ i) z)) = _
  rw [hexpand]
  simp only [complete, sub_smul, one_smul, Finset.sum_sub_distrib, centered, sub_zero]
  change N⁻¹ • (∑ y : X, (if x = y then N else 0) • z y) = _
  rw [hdelta, smul_smul, inv_mul_cancel (show N ≠ 0 from nonzeroCard), one_smul]

#print axioms centered_inversion

end UCFH.Wave52
