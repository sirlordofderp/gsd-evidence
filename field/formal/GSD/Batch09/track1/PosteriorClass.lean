import Mathlib.Tactic
open scoped BigOperators
namespace GSD9.PosteriorClass

/-- For a fixed source x, a finite class J of positive-mass outputs with
the same posterior admits an exact two-stage sampler. W is the conditional
channel row; p is the output marginal; mu is the source prior mass. -/
theorem class_mass {Y : Type*} (J : Finset Y) (W p : Y → ℝ) (mu v : ℝ)
    (h : ∀ j ∈ J, mu * W j = v * p j) :
    mu * (∑ j ∈ J, W j) = v * (∑ j ∈ J, p j) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl h

theorem resampling {Y : Type*} (J : Finset Y) (W p : Y → ℝ) (mu v : ℝ)
    (hmu : 0 < mu) (hm : 0 < ∑ j ∈ J, p j)
    (h : ∀ j ∈ J, mu * W j = v * p j) (y : Y) (hy : y ∈ J) :
    W y = (∑ j ∈ J, W j) * (p y / (∑ j ∈ J, p j)) := by
  have h1 := class_mass J W p mu v h
  have h2 := h y hy
  field_simp [ne_of_gt hm]
  apply mul_left_cancel₀ (ne_of_gt hmu)
  calc
    mu * (W y * ∑ j ∈ J, p j) = (mu * W y) * (∑ j ∈ J, p j) := by ring
    _ = (mu * (∑ j ∈ J, W j)) * p y := by rw [h1,h2]; ring
    _ = mu * ((∑ j ∈ J, W j) * p y) := by ring

theorem within_class_total {Y : Type*} (J : Finset Y) (p : Y → ℝ)
    (hm : 0 < ∑ j ∈ J, p j) : (∑ y ∈ J, (p y / (∑ j ∈ J, p j))) = 1 := by
  rw [← Finset.sum_div, div_self (ne_of_gt hm)]
end GSD9.PosteriorClass
