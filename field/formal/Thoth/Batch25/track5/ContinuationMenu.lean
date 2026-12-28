import Init.Data.List.Lemmas

namespace CSC25.ContinuationMenu

abbrev Word := List Bool

/-- Full dictionary-star membership for the literal menu consisting of 0 and 01. -/
inductive Accepted : Word → Prop
  | empty : Accepted []
  | zero (w : Word) : Accepted w → Accepted (false :: w)
  | zeroOne (w : Word) : Accepted w → Accepted (false :: true :: w)

def zeroOnly (z : Word) : Prop := ∃ n, z = List.replicate n false

def SameOn (menu : Word → Prop) (u v : Word) : Prop :=
  ∀ z, menu z → (Accepted (u ++ z) ↔ Accepted (v ++ z))

private theorem allZeros (n : Nat) : Accepted (List.replicate n false) := by
  induction n with
  | zero => exact .empty
  | succ n ih => exact .zero _ ih

/-- Histories epsilon and 0 coincide on all continuations in 0*. -/
theorem zero_menu_collapses : SameOn zeroOnly [] [false] := by
  rintro z ⟨n,rfl⟩
  exact ⟨fun _ => .zero _ (allZeros n), fun _ => allZeros n⟩

theorem one_separates : ¬ Accepted ([] ++ [true]) ∧ Accepted ([false] ++ [true]) := by
  refine ⟨?_, .zeroOne [] .empty⟩
  intro h
  cases h

/-- Enlarging the menu to include the same raw continuation 1 breaks the
    previous identification; neither history nor underlying dictionary changed. -/
theorem adding_one_strict (M : Word → Prop)
    (larger : ∀ z, zeroOnly z → M z) (one : M [true]) :
    (∀ u v, SameOn M u v → SameOn zeroOnly u v) ∧
    (SameOn zeroOnly [] [false] ∧ ¬ SameOn M [] [false]) := by
  refine ⟨fun _ _ h z hz => h z (larger z hz), zero_menu_collapses, ?_⟩
  intro h
  exact one_separates.1 ((h [true] one).mpr one_separates.2)

end CSC25.ContinuationMenu
