import Mathlib.Tactic
open scoped BigOperators

namespace GSD13.PosteriorRigidity

/-- Finite scalar martingale equality case, applied to each posterior coordinate.
p j i denotes jointly observing old i and new j. Mass need not be normalized. -/
theorem squared_jump_zero {Y : Type*} [Fintype Y] (p : Y → Y → ℝ) (v : Y → ℝ)
    (stationary : ∀ i, ∑ j, p j i = ∑ j, p i j)
    (mean : ∀ j, ∑ i, p j i * v i = (∑ i, p j i) * v j) :
    ∑ j, ∑ i, p j i * (v i - v j)^2 = 0 := by
  have hfirst : (∑ j, ∑ i, p j i * (v i)^2) = ∑ j, (∑ i, p j i) * (v j)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, stationary i]
  have hcross : (∑ j, ∑ i, (p j i * v i) * v j) = ∑ j, (∑ i, p j i) * (v j)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, mean j]
    ring
  have hlast : (∑ j, ∑ i, p j i * (v j)^2) = ∑ j, (∑ i, p j i) * (v j)^2 := by
    simp only [Finset.sum_mul]
  calc
    _ = ∑ j, ∑ i, ((p j i * (v i)^2 - (p j i * v i) * v j) -
        (p j i * v i) * v j + p j i * (v j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hfirst, hcross, hlast]; ring

/-- In any balanced finite coupling satisfying the conditional averaging equations,
a positive transition cannot cross posterior classes, even with infinitely many
coordinate labels (the observed outcome space itself is finite). -/
theorem positive_edge_same_posterior {Y X : Type*} [Fintype Y]
    (p : Y → Y → ℝ) (v : Y → X → ℝ) (nonneg : ∀ j i, 0 ≤ p j i)
    (stationary : ∀ i, ∑ j, p j i = ∑ j, p i j)
    (mean : ∀ j x, ∑ i, p j i * v i x = (∑ i, p j i) * v j x)
    {j i : Y} (hji : 0 < p j i) : v i = v j := by
  funext x
  have z := squared_jump_zero p (fun k => v k x) stationary (fun k => mean k x)
  have nn : ∀ a b, 0 ≤ p a b * (v b x - v a x)^2 := fun a b => mul_nonneg (nonneg a b) (sq_nonneg _)
  have zj := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => nn a b))).mp z j (Finset.mem_univ j)
  have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nn j b)).mp zj i (Finset.mem_univ i)
  have zs := (mul_eq_zero.mp zi).resolve_left (ne_of_gt hji)
  nlinarith [sq_nonneg (v i x - v j x)]
end GSD13.PosteriorRigidity
