import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic

namespace GSD6.Stem58
open BigOperators
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty X]
def Rows {I J : Type*} [Fintype J] (P : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def Recovers (P : X → Y → ℝ) (Q : Y → X → ℝ) : Prop :=
  ∀ x z, ∑ y, P x y * Q y z = if x = z then 1 else 0

theorem positive_forces (P : X → Y → ℝ) (Q : Y → X → ℝ)
    (hp : Rows P) (hq : Rows Q) (hr : Recovers P Q) {x z : X} {y : Y} (h : 0 < P x y)
    (hne : x ≠ z) : Q y z = 0 := by
  classical
  have hz := hr x z
  rw [if_neg hne] at hz
  have le : P x y * Q y z ≤ ∑ u, P x u * Q u z :=
    Finset.single_le_sum (fun u _ => mul_nonneg (hp.1 x u) (hq.1 u z)) (Finset.mem_univ y)
  rw [hz] at le
  rcases (mul_eq_zero.mp (le_antisymm le (mul_nonneg h.le (hq.1 y z)))) with hh | hh
  · exact False.elim (h.ne' hh)
  · exact hh

theorem criteria (P : X → Y → ℝ) (hp : Rows P) :
    (∃ Q, Rows Q ∧ Recovers P Q) ↔
      ∀ x z y, 0 < P x y → 0 < P z y → x = z := by
  classical
  constructor
  · rintro ⟨Q,hq,hr⟩ x z y h1 h2
    by_contra hne
    have zeros : ∀ k, Q y k = 0 := by
      intro k
      by_cases h : k = x
      · subst k
        exact positive_forces P Q hp hq hr h2 (Ne.symm hne)
      · exact positive_forces P Q hp hq hr h1 (Ne.symm h)
    have row := hq.2 y
    simp [zeros] at row
  · intro hh
    let dec (y : Y) : X := if h : ∃ x, 0 < P x y then Classical.choose h else Classical.arbitrary X
    have correct {x y} (h : 0 < P x y) : dec y = x := by
      have he : ∃ z, 0 < P z y := ⟨x,h⟩
      simp only [dec,dif_pos he]
      exact hh _ _ y (Classical.choose_spec he) h
    let Q (y : Y) (z : X) : ℝ := if z = dec y then 1 else 0
    refine ⟨Q,⟨?_,?_⟩,?_⟩
    · intro y z
      dsimp [Q]
      split <;> norm_num
    · intro y
      simp [Q]
    · intro x z
      have rewrite_terms : ∀ y, P x y * Q y z = if x = z then P x y else 0 := by
        intro y
        by_cases h : 0 < P x y
        · simp only [Q, correct h]
          by_cases eq : x = z
          · simp [eq]
          · simp [eq,Ne.symm eq]
        · have zero : P x y = 0 := le_antisymm (le_of_not_gt h) (hp.1 x y)
          simp [zero]
      simp only [rewrite_terms]
      by_cases eq : x = z
      · simpa only [if_pos eq] using hp.2 x
      · simp [eq]

end GSD6.Stem58
#print axioms GSD6.Stem58.positive_forces
#print axioms GSD6.Stem58.criteria
