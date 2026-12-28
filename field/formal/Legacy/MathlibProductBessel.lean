import MathlibBessel
import MathlibWalsh
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace UCFH.Wave41

universe u v w
variable {G : Type u} {I : Type v} {K : Type w}
variable [Group G] [Fintype G] [Fintype I] [DecidableEq I]

def uniform (_ : G) : ℚ := (Fintype.card G : ℚ)⁻¹

theorem uniform_nonnegative (g : G) : 0 ≤ uniform g := by
  have h : 0 ≤ (Fintype.card G : ℚ) := by exact_mod_cast Nat.zero_le (Fintype.card G)
  exact inv_nonneg.mpr h

def productWeight (t : G × G) : ℚ := uniform t.1 * uniform t.2

def productProbe (χ : I → G → ℚ) (ij : I × I) (t : G × G) : ℚ :=
  χ ij.1 t.1 * χ ij.2 t.2

theorem sign_orthogonality
    (χ : I → G → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hsq : ∀ i g, χ i g * χ i g = 1)
    (hne : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g)
    (i j : I) :
    UCFH.Wave40.dot uniform (χ i) (χ j) = if i = j then 1 else 0 := by
  have hnz : ∀ i g, χ i g ≠ 0 := by
    intro a g he
    have hs := hsq a g
    rw [he, zero_mul] at hs
    exact zero_ne_one hs
  have hc : (Fintype.card G : ℚ) ≠ 0 := by
    have hp : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast (Nat.ne_of_gt hp)
  calc
    UCFH.Wave40.dot uniform (χ i) (χ j) =
        ∑ g : G, (((Fintype.card G : ℚ)⁻¹) / χ i g) * χ j g := by
      unfold UCFH.Wave40.dot
      apply Finset.sum_congr rfl
      intro g _
      have hdiv : uniform g * χ i g = uniform g / χ i g := by
        apply (eq_div_iff (hnz i g)).mpr
        rw [mul_assoc, hsq i g, mul_one]
      rw [hdiv]
      rfl
    _ = if i = j then 1 else 0 :=
      UCFH.Wave31.normalized_character_weights χ hmul hnz hne hc i j

theorem product_dot_factor (a b c d : G → ℚ) :
    UCFH.Wave40.dot productWeight
      (fun t : G × G => a t.1 * b t.2) (fun t => c t.1 * d t.2) =
      UCFH.Wave40.dot uniform a c * UCFH.Wave40.dot uniform b d := by
  unfold UCFH.Wave40.dot productWeight
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem product_sign_orthogonality
    (χ : I → G → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hsq : ∀ i g, χ i g * χ i g = 1)
    (hne : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g)
    (ij kl : I × I) :
    UCFH.Wave40.dot productWeight (productProbe χ ij) (productProbe χ kl) =
      if ij = kl then 1 else 0 := by
  rcases ij with ⟨i,j⟩
  rcases kl with ⟨k,l⟩
  unfold productProbe
  rw [product_dot_factor, sign_orthogonality χ hmul hsq hne i k,
    sign_orthogonality χ hmul hsq hne j l]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

theorem double_fourier_residual_energy [Fintype K]
    (χ : I → G → ℚ) (e : G × G → K → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hsq : ∀ i g, χ i g * χ i g = 1)
    (hne : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g) :
    (∑ ij : I × I, ∑ k : K,
        (UCFH.Wave40.dot productWeight (fun t => e t k) (productProbe χ ij)) ^ 2) ≤
      ∑ k : K, UCFH.Wave40.dot productWeight (fun t => e t k) (fun t => e t k) :=
  UCFH.Wave40.finite_coordinate_bessel productWeight e (productProbe χ)
    (fun t => mul_nonneg (uniform_nonnegative t.1) (uniform_nonnegative t.2))
    (product_sign_orthogonality χ hmul hsq hne)

theorem boolean_sign_square (a : ZMod 2) :
    UCFH.Wave33.boolSign a * UCFH.Wave33.boolSign a = 1 := by
  rcases UCFH.Wave33.zmod_two_cases a with rfl | rfl <;>
    norm_num [UCFH.Wave33.boolSign]

#print axioms sign_orthogonality
#print axioms product_dot_factor
#print axioms product_sign_orthogonality
#print axioms double_fourier_residual_energy
#print axioms boolean_sign_square

end UCFH.Wave41
