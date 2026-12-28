import MathlibBessel

open scoped BigOperators

namespace UCFH.Wave46

open UCFH.Wave40

universe u v
variable {X : Type u} {J : Type v}
variable [Fintype X] [Fintype J] [DecidableEq J]

theorem orthogonal_bessel (p e : X → ℚ) (φ : J → X → ℚ)
    (p_nonneg : ∀ x, 0 ≤ p x)
    (hpos : ∀ j, 0 < dot p (φ j) (φ j))
    (horth : ∀ i j, i ≠ j → dot p (φ i) (φ j) = 0) :
    (∑ j : J, (dot p e (φ j))^2 / dot p (φ j) (φ j)) ≤ dot p e e := by
  let m : J → ℚ := fun j => dot p e (φ j)
  let n : J → ℚ := fun j => dot p (φ j) (φ j)
  let c : J → ℚ := fun j => m j / n j
  let q : X → ℚ := projection φ c
  have hcoeff (i : J) : dot p q (φ i) = m i := by
    change dot p (projection φ c) (φ i) = m i
    rw [dot_symmetric p (projection φ c) (φ i), dot_projection]
    rw [Finset.sum_eq_single i]
    · change (m i / n i) * n i = m i
      exact div_mul_cancel₀ (m i) (ne_of_gt (hpos i))
    · intro j _ hj
      rw [horth i j (Ne.symm hj), mul_zero]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hcross : dot p e q = ∑ j : J, m j ^ 2 / n j := by
    change dot p e (projection φ c) = _
    rw [dot_projection]
    apply Finset.sum_congr rfl
    intro j _
    change (m j / n j) * m j = m j ^ 2 / n j
    simp only [div_eq_mul_inv, pow_two]
    ring
  have hfit : dot p q q = ∑ j : J, m j ^ 2 / n j := by
    change dot p q (projection φ c) = _
    rw [dot_projection]
    simp only [hcoeff]
    change (∑ j : J, (m j / n j) * m j) = _
    apply Finset.sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv, pow_two]
    ring
  have hexp : (∑ x : X, p x * (e x - q x)^2) + dot p e q + dot p q e =
      dot p e e + dot p q q := by
    unfold dot
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hnonneg : 0 ≤ ∑ x : X, p x * (e x - q x)^2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (p_nonneg x) (sq_nonneg _))
  rw [dot_symmetric p q e, hcross, hfit] at hexp
  change (∑ j : J, m j ^ 2 / n j) ≤ dot p e e
  linarith only [hexp, hnonneg]

#print axioms orthogonal_bessel

end UCFH.Wave46
