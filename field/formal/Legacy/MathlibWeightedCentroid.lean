import MathlibBessel

open scoped BigOperators

namespace UCFH.Wave72

universe u v
variable {X : Type u} {K : Type v} [Fintype X]

def weightSum (p : X → ℚ) : ℚ := ∑ x : X, p x

def centroid (p y : X → ℚ) : ℚ := (∑ x : X, p x * y x) / weightSum p

def sqRisk (p y : X → ℚ) (r : ℚ) : ℚ := ∑ x : X, p x * (y x - r)^2

theorem centered_weighted_sum (p y : X → ℚ) (hp : weightSum p ≠ 0) :
    (∑ x : X, p x * (y x - centroid p y)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ x : X, p x * y x) - weightSum p * centroid p y = 0
  have h : centroid p y * weightSum p = ∑ x : X, p x * y x :=
    by unfold centroid; exact div_mul_cancel₀ _ hp
  rw [mul_comm (weightSum p), h, sub_self]

theorem weighted_variance_decomposition (p y : X → ℚ) (hp : weightSum p ≠ 0) (r : ℚ) :
    sqRisk p y r = sqRisk p y (centroid p y) + weightSum p * (r - centroid p y)^2 := by
  let m := centroid p y
  have h :
      sqRisk p y r = (∑ x : X, p x * (y x - m)^2) +
        ((∑ x : X, p x * (y x - m)) * (2 * (m - r)) +
          (∑ x : X, p x) * (r - m)^2) := by
    unfold sqRisk
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h]
  change _ + ((∑ x : X, p x * (y x - centroid p y)) * _ + _) = _
  rw [centered_weighted_sum p y hp, zero_mul, zero_add]; rfl

theorem centroid_minimizes (p y : X → ℚ) (hp : 0 < weightSum p) (r : ℚ) :
    sqRisk p y (centroid p y) ≤ sqRisk p y r := by
  rw [weighted_variance_decomposition p y (ne_of_gt hp) r]
  exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))

theorem centroid_unique (p y : X → ℚ) (hp : 0 < weightSum p) (r : ℚ)
    (he : sqRisk p y r = sqRisk p y (centroid p y)) : r = centroid p y := by
  rw [weighted_variance_decomposition p y (ne_of_gt hp) r] at he
  by_contra hn
  have hpos : 0 < weightSum p * (r - centroid p y)^2 :=
    mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  linarith only [he, hpos]

theorem coordinate_variance_decomposition [Fintype K]
    (p : X → ℚ) (y : X → K → ℚ) (hp : weightSum p ≠ 0) (r : K → ℚ) :
    (∑ k : K, sqRisk p (fun x => y x k) (r k)) =
      (∑ k : K, sqRisk p (fun x => y x k) (centroid p (fun x => y x k))) +
        weightSum p * ∑ k : K, (r k - centroid p (fun x => y x k))^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl
    (fun k _ => weighted_variance_decomposition p (fun x => y x k) hp (r k))

#print axioms weighted_variance_decomposition
#print axioms centroid_minimizes
#print axioms centroid_unique
#print axioms coordinate_variance_decomposition

end UCFH.Wave72
