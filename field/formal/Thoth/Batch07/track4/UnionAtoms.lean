import Mathlib.Tactic
namespace CSC07.UnionAtoms
variable {U : Type} [DecidableEq U]
abbrev Mask (U : Type) := Finset U
inductive Gen (D : Mask U → Prop) : Mask U → Prop where
  | empty : Gen D ∅
  | atom {x} : D x → Gen D x
  | join {x y} : Gen D x → Gen D y → Gen D (x ∪ y)

def Irred (M : Mask U → Prop) (x : Mask U) :=
  M x ∧ x ≠ ∅ ∧ ∀ a b, M a → M b → a ∪ b = x → a=x ∨ b=x

theorem every_dictionary (D : Mask U → Prop) (x : Mask U) (h : Irred (Gen D) x) : D x := by
  obtain ⟨hx,hne,hi⟩ := h
  induction hx with
  | empty => exact (hne rfl).elim
  | atom d => exact d
  | @join a b ha hb ia ib =>
    rcases hi a b ha hb rfl with e|e
    · rw [← e] at hne hi ⊢
      exact ia hne hi
    · rw [← e] at hne hi ⊢
      exact ib hne hi

theorem reconstruct (M : Mask U → Prop) (x : Mask U) (hx : M x) : Gen (Irred M) x := by
  classical
  suffices aux : ∀ n y, y.card ≤ n → M y → Gen (Irred M) y by exact aux _ x le_rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hky my
    by_cases emp : y = ∅
    · rw [emp]; exact .empty
    by_cases irr : Irred M y
    · exact .atom irr
    unfold Irred at irr
    push_neg at irr
    obtain ⟨a,b,ma,mb,e,ane,bne⟩ := irr my emp
    have sa : a ⊆ y := e ▸ Finset.subset_union_left a b
    have sb : b ⊆ y := e ▸ Finset.subset_union_right a b
    have ac := Finset.card_lt_card (ssubset_of_subset_of_ne sa ane)
    have bc := Finset.card_lt_card (ssubset_of_subset_of_ne sb bne)
    rw [← e]
    exact .join (ih a.card (by omega) a le_rfl ma) (ih b.card (by omega) b le_rfl mb)

theorem least_basis (D : Mask U → Prop) (x : Mask U) :
    Gen (Irred (Gen D)) x ↔ Gen D x := by
  constructor
  · intro h
    induction h with
    | empty => exact .empty
    | atom ha => exact ha.1
    | join _ _ a b => exact .join a b
  · exact reconstruct _ _
end CSC07.UnionAtoms
