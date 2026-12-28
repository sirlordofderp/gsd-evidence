import Mathlib.Tactic
/-! C45/G2: exact squared bias in an equilateral decoder under a fixed-depth
binary random source. Model counts are integers, and output coordinates are real. -/
namespace GSD.B05.Omega50.Triangle
def form (x y z : ℤ) : ℤ := x^2+y^2+z^2-x*y-y*z-x*z
theorem dyadic_not_three (B : ℕ) : 2^B % 3 ≠ 0 := by
  induction B with
  | zero => decide
  | succ B ih =>
    rw [pow_succ, Nat.mul_mod]
    have h := Nat.mod_lt (2^B) (by decide : 0 < 3)
    omega

theorem form_lower (a b c : ℕ) (h : (a+b+c)%3 ≠ 0) : 1 ≤ form a b c := by
  have id : 2 * form a b c = ((a:ℤ)-b)^2 + ((b:ℤ)-c)^2 + ((a:ℤ)-c)^2 := by dsimp [form]; ring
  by_cases hab : a=b
  · by_cases hbc : b=c
    · subst a; subst c; omega
    · have hh : (b:ℤ) ≠ c := by exact_mod_cast hbc
      have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hh)
      nlinarith [sq_nonneg ((a:ℤ)-b),sq_nonneg ((a:ℤ)-c)]
  · have hh : (a:ℤ) ≠ b := by exact_mod_cast hab
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hh)
    nlinarith [sq_nonneg ((b:ℤ)-c),sq_nonneg ((a:ℤ)-c)]

theorem balanced_attains (q : ℕ) (h : q%3 ≠ 0) :
    ∃ a b c : ℕ, a+b+c=q ∧ form a b c=1 := by
  let k := q/3
  have : q%3=1 ∨ q%3=2 := by omega
  rcases this with hh|hh
  · refine ⟨k+1,k,k,by dsimp [k]; omega,?_⟩
    push_cast; dsimp [form]; push_cast; ring
  · refine ⟨k+1,k+1,k,by dsimp [k]; omega,?_⟩
    push_cast; dsimp [form]; push_cast; ring

noncomputable def squaredBias (q a b c : ℕ) (R : ℝ) : ℝ :=
    (R/(q:ℝ) * ((a:ℝ)-(b:ℝ)/2-(c:ℝ)/2))^2 +
    (R/(q:ℝ) * (Real.sqrt 3 / 2 * ((b:ℝ)-(c:ℝ))))^2

theorem spherical_identity (q a b c : ℕ) (R : ℝ) :
    squaredBias q a b c R = (R/(q:ℝ))^2 * (form a b c:ℝ) := by
  dsimp [squaredBias,form]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem exact_minimum (B : ℕ) (R : ℝ) :
    let q := 2^B
    (∀ a b c : ℕ, a+b+c=q → (R/(q:ℝ))^2 ≤ squaredBias q a b c R) ∧
    (∃ a b c : ℕ, a+b+c=q ∧ squaredBias q a b c R=(R/(q:ℝ))^2) := by
  dsimp only
  constructor
  · intro a b c eqn
    have h := form_lower a b c (by rw [eqn]; exact dyadic_not_three B)
    have hh : (1:ℝ) ≤ (form a b c:ℝ) := by exact_mod_cast h
    rw [spherical_identity]
    simpa using mul_le_mul_of_nonneg_left hh (sq_nonneg (R/((2^B:ℕ):ℝ)))
  · obtain ⟨a,b,c,habc,hone⟩ := balanced_attains _ (dyadic_not_three B)
    exact ⟨a,b,c,habc,by rw [spherical_identity,hone]; simp⟩
end GSD.B05.Omega50.Triangle
#print axioms GSD.B05.Omega50.Triangle.dyadic_not_three
#print axioms GSD.B05.Omega50.Triangle.form_lower
#print axioms GSD.B05.Omega50.Triangle.balanced_attains
#print axioms GSD.B05.Omega50.Triangle.spherical_identity
#print axioms GSD.B05.Omega50.Triangle.exact_minimum
