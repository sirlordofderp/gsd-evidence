import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Algebra.BigOperators.Group.Finset

open scoped BigOperators

namespace UCFH.Wave31

universe u v w
variable {K : Type u} {G : Type v} {I : Type w}
variable [Field K] [Group G] [Fintype G]

def shiftLeft (h : G) : G ≃ G where
  toFun := fun g => h * g
  invFun := fun g => h⁻¹ * g
  left_inv := by
    intro g
    simp [← mul_assoc]
  right_inv := by
    intro g
    simp [← mul_assoc]

def Multiplicative (χ : G → K) : Prop :=
  ∀ h g, χ (h * g) = χ h * χ g

theorem sum_eq_character_mul_sum (χ : G → K)
    (hmul : Multiplicative χ) (h : G) :
    (∑ g : G, χ g) = χ h * ∑ g : G, χ g := by
  calc
    (∑ g : G, χ g) = ∑ g : G, χ (h * g) :=
      (Equiv.sum_comp (shiftLeft h) χ).symm
    _ = ∑ g : G, χ h * χ g := by
      apply Finset.sum_congr rfl
      intro g _
      exact hmul h g
    _ = χ h * ∑ g : G, χ g := by rw [Finset.mul_sum]

theorem nontrivial_character_sum_zero (χ : G → K)
    (hmul : Multiplicative χ) (h : G) (hne : χ h ≠ 1) :
    (∑ g : G, χ g) = 0 := by
  have hz : (χ h - 1) * (∑ g : G, χ g) = 0 := by
    rw [sub_mul, one_mul, ← sum_eq_character_mul_sum χ hmul h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

theorem ratio_multiplicative (χ ψ : G → K)
    (hχ : Multiplicative χ) (hψ : Multiplicative ψ) :
    Multiplicative (fun g => χ g / ψ g) := by
  intro h g
  change χ (h * g) / ψ (h * g) = (χ h / ψ h) * (χ g / ψ g)
  rw [hχ h g, hψ h g, div_mul_div_comm]

theorem cross_sum_zero (χ ψ : G → K)
    (hχ : Multiplicative χ) (hψ : Multiplicative ψ)
    (h : G) (hψ0 : ψ h ≠ 0) (hdiff : χ h ≠ ψ h) :
    (∑ g : G, χ g / ψ g) = 0 := by
  apply nontrivial_character_sum_zero (fun g => χ g / ψ g)
    (ratio_multiplicative χ ψ hχ hψ) h
  intro heq
  have hm := (div_eq_iff hψ0).mp heq
  exact hdiff (by simpa only [one_mul] using hm)

theorem diagonal_sum (χ : G → K) (hnz : ∀ g, χ g ≠ 0) :
    (∑ g : G, χ g / χ g) = (Fintype.card G : K) := by
  calc
    (∑ g : G, χ g / χ g) = ∑ _g : G, (1 : K) := by
      apply Finset.sum_congr rfl
      intro g _
      exact div_self (hnz g)
    _ = (Fintype.card G : K) := by simp

theorem normalized_character_weights [DecidableEq I]
    (χ : I → G → K)
    (hmul : ∀ i, Multiplicative (χ i))
    (hnz : ∀ i g, χ i g ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ h, χ i h ≠ χ j h)
    (hcard : (Fintype.card G : K) ≠ 0)
    (i j : I) :
    (∑ g : G, (((Fintype.card G : K)⁻¹) / χ i g) * χ j g) =
      if i = j then 1 else 0 := by
  calc
    (∑ g : G, (((Fintype.card G : K)⁻¹) / χ i g) * χ j g) =
        ((Fintype.card G : K)⁻¹) * ∑ g : G, χ j g / χ i g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst j
        rw [diagonal_sum (χ i) (hnz i), inv_mul_cancel hcard, if_pos rfl]
      · obtain ⟨h, hd⟩ := distinct j i (Ne.symm hij)
        rw [cross_sum_zero (χ j) (χ i) (hmul j) (hmul i) h (hnz i h) hd,
          mul_zero, if_neg hij]

#print axioms sum_eq_character_mul_sum
#print axioms nontrivial_character_sum_zero
#print axioms ratio_multiplicative
#print axioms cross_sum_zero
#print axioms diagonal_sum
#print axioms normalized_character_weights

end UCFH.Wave31
