import Mathlib.Tactic

namespace GSD10.PackedSlots

variable {J B : Type*} [Fintype J] [DecidableEq B]
abbrev slots (d : J → Nat) (assign : J → B) (b : B) := (j : {j : J // assign j = b}) × Fin (d j.1)

theorem bin_count (d : J → Nat) (assign : J → B) (b : B) :
    Fintype.card (slots d assign b) = ∑ j : {j : J // assign j = b}, d j.1 := by
  simp [slots, Fintype.card_sigma]

theorem fixed_assignment (d : J → Nat) (assign : J → B) (m : Nat) :
    (∀ b, Nonempty (slots d assign b ↪ Fin m)) ↔
    (∀ b, (∑ j : {j : J // assign j = b}, d j.1) ≤ m) := by
  simp_rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, bin_count]

end GSD10.PackedSlots
