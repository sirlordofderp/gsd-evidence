import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

namespace GSD.Batch48.LexAccessOrder

def pairedLex : List (Bool × Bool) → Bool
  | [] => true
  | (x,y) :: xs => if x = y then pairedLex xs else x

abbrev State := Bool × Bool

def plus (s : State) (x : Bool) : State :=
  if s.1 then s else (false,x)

def minus (s : State) (y : Bool) : State :=
  if s.1 then s else if s.2 = y then (false,false) else (true,s.2)

def decision (s : State) : Bool := !s.1 || s.2

def run : List (Bool × Bool) → State → Bool
  | [], s => decision s
  | (x,y) :: xs, s => run xs (minus (plus s x) y)

theorem four_labels : Fintype.card State = 4 := by decide

theorem strict_absorbs (xs : List (Bool × Bool)) (v : Bool) :
    run xs (true,v) = v := by
  induction xs with
  | nil => simp [run, decision]
  | cons a as ih =>
    rcases a with ⟨x,y⟩
    simpa [run, plus, minus] using ih

theorem interleaved_correct (xs : List (Bool × Bool)) :
    run xs (false,false) = pairedLex xs := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    rcases a with ⟨x,y⟩
    cases x <;> cases y <;> simp [run, pairedLex, plus, minus, ih, strict_absorbs]

theorem block_midpoint_injective {A S : Type*} [LinearOrder A]
    (store : A → S) (replay : S → A → Bool)
    (exactOutput : ∀ x y, replay (store x) y = decide (y ≤ x)) :
    Function.Injective store := by
  intro x z h
  have he (y : A) : decide (y ≤ x) = decide (y ≤ z) :=
    (exactOutput x y).symm.trans ((congrArg (fun s => replay s y) h).trans (exactOutput z y))
  exact le_antisymm
    (of_decide_eq_true ((he x).symm.trans (decide_eq_true (le_refl x))))
    (of_decide_eq_true ((he z).trans (decide_eq_true (le_refl z))))

/-- Fin values denote the supplied ascending lex ranks at midpoint. -/
theorem ranked_block_lower (k : ℕ) (S : Type) [Fintype S]
    (store : Fin (2^k) → S) (replay : S → Fin (2^k) → Bool)
    (exactOutput : ∀ x y, replay (store x) y = decide (y ≤ x)) :
    2^k ≤ Fintype.card S := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective store (block_midpoint_injective store replay exactOutput)

theorem ranked_block_attained (k : ℕ) :
    Fintype.card (Fin (2^k)) = 2^k ∧
      ∃ (store : Fin (2^k) → Fin (2^k)) (replay : Fin (2^k) → Fin (2^k) → Bool),
        ∀ x y, replay (store x) y = decide (y ≤ x) :=
  ⟨Fintype.card_fin _, id, fun x y => decide (y ≤ x), fun _ _ => rfl⟩

#print axioms four_labels
#print axioms strict_absorbs
#print axioms interleaved_correct
#print axioms block_midpoint_injective
#print axioms ranked_block_lower
#print axioms ranked_block_attained

end GSD.Batch48.LexAccessOrder
