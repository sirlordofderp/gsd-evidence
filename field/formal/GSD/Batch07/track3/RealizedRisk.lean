import Mathlib.Tactic
open scoped BigOperators
namespace GSD7.Risk
variable {I J : Type} [Fintype I] [Fintype J]
def risk (p : I → ℝ) (q : J → ℝ) (x y : I → ℝ) (v w : J → ℝ) :=
  ∑ i, p i * ∑ j, q j * ((x i-v j)^2+(y i-w j)^2)

/-- Independent draws, a unit target and constant-radius decoder. Decoder mean
is computed from the actual q, not the ideal law it approximates. -/
theorem exact (p : I → ℝ) (q : J → ℝ) (x y : I → ℝ) (v w : J → ℝ) (R : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (hu : ∀ i, x i^2 + y i^2 = 1) (hv : ∀ j, v j^2+w j^2=R^2) :
    risk p q x y v w = 1+R^2 - 2*((∑ i, p i*x i)*(∑ j, q j*v j)
      +(∑ i, p i*y i)*(∑ j, q j*w j)) := by
  have coord (i : I) (j : J) :
      q j*((x i-v j)^2+(y i-w j)^2) =
        q j*(1+R^2) - (2*x i)*(q j*v j) - (2*y i)*(q j*w j) := by
    rw [←hu i,←hv j]; ring
  unfold risk
  simp_rw [coord,Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq, one_mul]
  simp only [mul_sub]
  simp only [Finset.sum_sub_distrib,←mul_assoc,← Finset.sum_mul,hp,one_mul]
  simp only [show ∀ i, p i*2*x i = (p i*x i)*2 by intro i; ring,
    show ∀ i, p i*2*y i = (p i*y i)*2 by intro i; ring, ← Finset.sum_mul]
  ring

theorem endpoint (l u c a R : ℝ) (hl : l ≤ a) (hu : a ≤ u) :
    1+R^2-2*(a*c) ≤ 1+R^2-2*min (l*c) (u*c) := by
  by_cases h : 0 ≤ c
  · have g := mul_le_mul_of_nonneg_right hl h
    linarith [min_le_left (l*c) (u*c)]
  · have g := mul_le_mul_of_nonpos_right hu (le_of_not_ge h)
    linarith [min_le_right (l*c) (u*c)]
theorem sharp (l u c R : ℝ) :
    max (1+R^2-2*(l*c)) (1+R^2-2*(u*c)) = 1+R^2-2*min (l*c) (u*c) := by
  by_cases h : l*c ≤ u*c
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · have h' := le_of_not_ge h; rw [min_eq_right h',max_eq_right (by linarith)]
end GSD7.Risk

#print axioms GSD7.Risk.exact
#print axioms GSD7.Risk.endpoint
#print axioms GSD7.Risk.sharp
