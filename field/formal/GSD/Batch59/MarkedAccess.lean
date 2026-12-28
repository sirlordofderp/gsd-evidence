import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Review.Access
open Module FiniteDimensional
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

theorem rank_floor [Module.Finite ℝ Y] {I : Type} (e : X →ₗ[ℝ] Y)
    (f : I → X → ℝ) (g : I → Y → ℝ)
    (sep : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (read : ∀ i x, g i (e x) = f i x) :
    finrank ℝ X ≤ finrank ℝ Y := by
  apply LinearMap.finrank_le_finrank_of_injective (f := e)
  intro x y h
  apply sep
  intro i
  rw [← read, ← read, h]

theorem discard_loss {A B D : Type} [Zero B] [Zero D] (pair : A → B → D)
    (zero : ∀ x, pair x 0 = 0) {x y : A} (h : x ≠ y) :
    ¬ ∃ recover : D → A, ∀ a b, recover (pair a b) = a := by
  rintro ⟨r, hr⟩
  apply h
  exact (hr x 0).symm.trans ((congrArg r ((zero x).trans (zero y).symm)).trans (hr y 0))

theorem kernel_band (a b : ℝ) (H S : X → ℝ) (lo : ∀ x, a * H x ≤ S x)
    (hi : ∀ x, S x ≤ b * H x) {x : X} (h : H x = 0) : S x = 0 := by
  have l := lo x
  have r := hi x
  rw [h, mul_zero] at l r
  exact le_antisymm r l

theorem diagnostic :
    let form := fun x y : ℝ => x^2/2 + 2*y^2
    0 ≤ form 1 0 ∧ form 1 0 ≤ 1 ∧ 1 < form 0 1 := by norm_num

theorem radius (m d : ℝ) (hd : 0 ≤ d) :
    (∀ y : ℝ, d ≤ max |m+d-y| |m-d-y|) ∧ max |m+d-m| |m-d-m| = d := by
  constructor
  · intro y
    rcases le_total y m with h|h
    · exact le_max_of_le_left (le_trans (by linarith : d ≤ m+d-y) (le_abs_self _))
    · exact le_max_of_le_right (le_trans (by linarith : d ≤ -(m-d-y)) (neg_le_abs _))
  · rw [show m+d-m=d by ring, show m-d-m= -d by ring, abs_neg, abs_of_nonneg hd, max_self]

#print axioms rank_floor
#print axioms discard_loss
#print axioms kernel_band
#print axioms diagnostic
#print axioms radius
end Review.Access
