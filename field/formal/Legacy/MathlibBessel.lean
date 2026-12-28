import MathlibThreshold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace UCFH.Wave40

universe u v w
variable {X : Type u} {I : Type v} {K : Type w}
variable [Fintype X] [Fintype I]

def dot (p e f : X → ℚ) : ℚ :=
  ∑ x : X, p x * e x * f x

def projection (φ : I → X → ℚ) (c : I → ℚ) (x : X) : ℚ :=
  ∑ i : I, c i * φ i x

theorem dot_projection (p e : X → ℚ) (φ : I → X → ℚ) (c : I → ℚ) :
    dot p e (projection φ c) = ∑ i : I, c i * dot p e (φ i) := by
  unfold dot projection
  calc
    (∑ x : X, p x * e x * ∑ i : I, c i * φ i x) =
        ∑ x : X, ∑ i : I, c i * (p x * e x * φ i x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i : I, ∑ x : X, c i * (p x * e x * φ i x) :=
      Finset.sum_comm
    _ = ∑ i : I, c i * ∑ x : X, p x * e x * φ i x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

theorem dot_symmetric (p e f : X → ℚ) : dot p e f = dot p f e := by
  unfold dot
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem scalar_bessel [DecidableEq I] (p e : X → ℚ) (φ : I → X → ℚ)
    (p_nonneg : ∀ x, 0 ≤ p x)
    (orth : ∀ i j, dot p (φ i) (φ j) = if i = j then 1 else 0) :
    (∑ i : I, (dot p e (φ i)) ^ 2) ≤ dot p e e := by
  let c : I → ℚ := fun i => dot p e (φ i)
  let q : X → ℚ := projection φ c
  have hcoeff (i : I) : dot p q (φ i) = c i := by
    change dot p (projection φ c) (φ i) = c i
    rw [dot_symmetric p (projection φ c) (φ i), dot_projection]
    simp only [orth]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hcross : dot p e q = ∑ i : I, c i ^ 2 := by
    change dot p e (projection φ c) = _
    rw [dot_projection]
    exact Finset.sum_congr rfl (fun i _ => by change c i * c i = c i ^ 2; ring)
  have hfit : dot p q q = ∑ i : I, c i ^ 2 := by
    change dot p q (projection φ c) = _
    rw [dot_projection]
    simp only [hcoeff, pow_two]
  have hswap : dot p q e = dot p e q := dot_symmetric p q e
  have hexp : (∑ x : X, p x * (e x - q x)^2) + dot p e q + dot p q e =
      dot p e e + dot p q q := by
    unfold dot
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hpos : 0 ≤ ∑ x : X, p x * (e x - q x)^2 := by
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (p_nonneg x) (sq_nonneg _))
  rw [hswap, hcross, hfit] at hexp
  change (∑ i : I, c i ^ 2) ≤ dot p e e
  linarith only [hexp, hpos]

theorem finite_coordinate_bessel [Fintype K] [DecidableEq I]
    (p : X → ℚ) (e : X → K → ℚ) (φ : I → X → ℚ)
    (p_nonneg : ∀ x, 0 ≤ p x)
    (orth : ∀ i j, dot p (φ i) (φ j) = if i = j then 1 else 0) :
    (∑ i : I, ∑ k : K, (dot p (fun x => e x k) (φ i)) ^ 2) ≤
      ∑ k : K, dot p (fun x => e x k) (fun x => e x k) := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum
    (fun k _ => scalar_bessel p (fun x => e x k) φ p_nonneg orth)

#print axioms dot_projection
#print axioms scalar_bessel
#print axioms finite_coordinate_bessel

end UCFH.Wave40
