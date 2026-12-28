import Mathlib.Tactic
/-! C10/G1: scalar nonlinear generator, two explicit atomic laws; not the general
    relative-interior theorem. C41/G1: sharp affine approximation to x² on [0,1]
    and the exact moment gap for finite atomic laws. -/
namespace GSD.Omega50.Moments
open Finset
/-- Scanning the two-atom endpoint law and a point mass shows precisely when
    this experiment distinguishes the unweighted and feedback-weighted drifts. -/
theorem generator_alias (m : ℝ) (hl : -1 < m) (hu : m < 1) :
    let p := (1+m)/2
    0 < p ∧ p < 1 ∧ p*1 + (1-p)*(-1) = m ∧
    p*(1-(1:ℝ)^2)+(1-p)*(1-(-1:ℝ)^2) = 0 ∧
    0 < 1-m^2 ∧ (m*(1-m^2) = 0 ↔ m = 0) := by
  dsimp
  have h : 0 < 1-m^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+m by linarith)]
  refine ⟨by linarith, by linarith, by ring, by ring, h, ?_⟩
  simp [mul_eq_zero, ne_of_gt h]

/-- Finite atomic laws on [0,1]. Weights may vanish. -/
theorem square_moment_bounds {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (m : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hone : ∑ i ∈ s, p i = 1) (hmean : ∑ i ∈ s, p i*x i = m) :
    m^2 ≤ ∑ i ∈ s, p i * x i^2 ∧ ∑ i ∈ s, p i * x i^2 ≤ m := by
  constructor
  · have h := sum_nonneg (s := s) (fun i hi => mul_nonneg (hp i hi) (sq_nonneg (x i-m)))
    have heq : ∀ i, p i*(x i-m)^2 = p i*x i^2 - (p i*x i)*(2*m) + p i*m^2 := by intro i; ring
    simp only [heq, sum_add_distrib, sum_sub_distrib, ← sum_mul, hone, hmean] at h
    nlinarith
  · rw [← hmean]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (by nlinarith [(mul_nonneg (hx i hi).1 (sub_nonneg.mpr (hx i hi).2))]) (hp i hi))

/-- These two laws attain the preceding upper and lower second-moment endpoints:
    point mass at m, versus masses m and 1−m at 1 and 0. -/
theorem extreme_law_gap (m : ℝ) (hl : 0 ≤ m) (hu : m ≤ 1) :
    0 ≤ m ∧ 0 ≤ 1-m ∧ m*1+(1-m)*0 = m ∧
    (m*1^2+(1-m)*0^2)-m^2 = m-m^2 := by
  exact ⟨hl, sub_nonneg.mpr hu, by ring, by ring⟩

theorem affine_error_floor (a b e : ℝ)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x^2 - (a*x+b)| ≤ e) :
    1/8 ≤ e := by
  have h0 := abs_le.mp (h 0 (by norm_num) (by norm_num))
  have h1 := abs_le.mp (h 1 (by norm_num) (by norm_num))
  have hm := abs_le.mp (h (1/2) (by norm_num) (by norm_num))
  norm_num at h0 h1 hm ⊢
  linarith

theorem affine_error_attained (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 1) :
    |x^2 - (x-1/8)| ≤ 1/8 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-1/2), mul_nonneg hl (sub_nonneg.mpr hu)]
end GSD.Omega50.Moments
#print axioms GSD.Omega50.Moments.generator_alias
#print axioms GSD.Omega50.Moments.square_moment_bounds
#print axioms GSD.Omega50.Moments.extreme_law_gap
#print axioms GSD.Omega50.Moments.affine_error_floor
#print axioms GSD.Omega50.Moments.affine_error_attained
