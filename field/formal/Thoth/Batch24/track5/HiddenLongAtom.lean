import Init.Data.List.Lemmas
import Init.Omega

namespace CSC24.HiddenLongAtom

abbrev Word := List Bool

/-- Closure under any finite sequence of tokens from the literal menu. -/
inductive Generated (menu : Word → Prop) : Word → Prop
  | empty : Generated menu []
  | add (u v : Word) : menu u → Generated menu v → Generated menu (u ++ v)

def basic (u : Word) : Prop := u = [false]
def hidden (H : Nat) : Word := List.replicate (H + 1) true
def extended (H : Nat) (u : Word) : Prop := basic u ∨ u = hidden H

theorem hidden_length (H : Nat) : (hidden H).length = H+1 := List.length_replicate _ _

private theorem grow (H : Nat) {w : Word} (g : Generated basic w) :
    Generated (extended H) w := by
  induction g with
  | empty => exact .empty
  | add u v hu _ ih => exact .add u v (Or.inl hu) ih

private theorem shrink (H : Nat) {w : Word} (g : Generated (extended H) w) :
    w.length ≤ H → Generated basic w := by
  induction g with
  | empty => exact fun _ => .empty
  | add u v hu _ ih =>
    intro h
    rw [List.length_append] at h
    rcases hu with hu | rfl
    · exact .add u v hu (ih (by omega))
    · rw [hidden_length] at h
      omega

/-- All reset answers coincide, not merely answers on sampled short words. -/
theorem short_queries_identical (H : Nat) (w : Word) (short : w.length ≤ H) :
    Generated basic w ↔ Generated (extended H) w :=
  ⟨grow H, fun hw => shrink H hw short⟩

private theorem falseHead {w : Word} (g : Generated basic w) :
    w = [] ∨ ∃ tail, w = false :: tail := by
  cases g with
  | empty => exact Or.inl rfl
  | add u v hu _ =>
    change u = [false] at hu
    subst u
    exact Or.inr ⟨v,rfl⟩

/-- A literal witness just one letter beyond the licensed query horizon. -/
theorem first_unseen_witness (H : Nat) :
    ¬ Generated basic (hidden H) ∧ Generated (extended H) (hidden H) := by
  constructor
  · intro g
    rcases falseHead g with h | ⟨t,h⟩
    · change true :: List.replicate H true = [] at h
      contradiction
    · change true :: List.replicate H true = false :: t at h
      exact Bool.noConfusion (List.cons.inj h).1
  · have token : extended H (hidden H) := Or.inr rfl
    simpa using (Generated.add (hidden H) [] token Generated.empty)

/-- A predictor using a common table of all short answers cannot be exact for
    both worlds: one fixed output at the longer witness cannot fit both. -/
theorem common_prediction_not_exact (H : Nat) (prediction : Prop) :
    ¬ ((prediction ↔ Generated basic (hidden H)) ∧
       (prediction ↔ Generated (extended H) (hidden H))) := by
  rintro ⟨base,ext⟩
  exact (first_unseen_witness H).1 (base.mp (ext.mpr (first_unseen_witness H).2))

end CSC24.HiddenLongAtom
