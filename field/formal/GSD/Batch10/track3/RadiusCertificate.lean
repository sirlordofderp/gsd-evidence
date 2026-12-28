import Mathlib.Tactic

namespace GSD10.RadiusCertificate

open scoped BigOperators

/-- A signed residual represented as a nonnegative combination of feasible rows. -/
theorem multiplier_bound {I : Type*} [Fintype I] (w row rhs : I → ℚ)
    (pos : ∀ i, 0 ≤ w i) (feasible : ∀ i, row i ≤ rhs i) :
    (∑ i, w i * row i) ≤ ∑ i, w i * rhs i :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (feasible i) (pos i))

theorem midpoint_bound (target linear U V : ℚ)
    (h₁ : target - linear ≤ U) (h₂ : -(target-linear) ≤ V) :
    |target - (linear + (U-V)/2)| ≤ (U+V)/2 := by
  rw [abs_le]; constructor <;> linarith

theorem indistinguishable_lower (a b pred radius : ℚ)
    (ha : |a-pred| ≤ radius) (hb : |b-pred| ≤ radius) : (a-b)/2 ≤ radius := by
  rw [abs_le] at ha hb; linarith [ha.2,hb.1]

/-- No affine predictor beats radius 1/2 on (-1,1),(0,0),(1,1). -/
theorem nonconvex_gap (s t r : ℚ)
    (hm : |1 - (-s+t)| ≤ r) (hz : |0 - t| ≤ r) (hp : |1 - (s+t)| ≤ r) :
    (1:ℚ)/2 ≤ r := by
  rw [abs_le] at hm hz hp; linarith [hm.2,hz.1,hp.2]

theorem constant_attains : |(1:ℚ)-1/2| = 1/2 ∧ |(0:ℚ)-1/2| = 1/2 := by norm_num
end GSD10.RadiusCertificate
