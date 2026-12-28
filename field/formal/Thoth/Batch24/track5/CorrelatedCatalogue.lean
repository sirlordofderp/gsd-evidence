import Init.Data.List.Lemmas

namespace CSC24.CorrelatedCatalogue

/-- The single input symbol stands for literal 0. The only possible tokens after
    the specified retirement are the two-zero and the three-zero word. -/
abbrev Word := List Unit
def zeros (n : Nat) : Word := List.replicate n ()

inductive Built (two three : Bool) : Word → Prop
  | empty : Built two three []
  | addTwo (w : Word) : two = true → Built two three w → Built two three (() :: () :: w)
  | addThree (w : Word) : three = true → Built two three w → Built two three (() :: () :: () :: w)

/-- Inspect the two possible first tokens; an empty concatenation is legal. -/
def accepts (two three : Bool) : Word → Bool
  | [] => true
  | [_] => false
  | [_,_] => two
  | _ :: _ :: a :: w => (two && accepts two three (a :: w)) || (three && accepts two three w)

theorem accepts_exact (two three : Bool) (w : Word) :
    accepts two three w = true ↔ Built two three w := by
  constructor
  · intro h
    match w with
    | [] => exact .empty
    | [()] => contradiction
    | [(),()] => exact .addTwo [] h .empty
    | () :: () :: () :: s =>
      simp only [accepts, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨ht,hs⟩ | ⟨ht,hs⟩
      · exact .addTwo (() :: s) ht ((accepts_exact two three (() :: s)).mp hs)
      · exact .addThree s ht ((accepts_exact two three s).mp hs)
  · intro h
    induction h with
    | empty => rfl
    | addTwo s ht _ ih =>
      cases s with
      | nil => exact ht
      | cons a as => simp only [accepts, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inl ⟨ht,ih⟩
    | addThree s ht _ ih => simp only [accepts, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inr ⟨ht,ih⟩

def feasible (two three : Bool) : Prop :=
  Built two three (zeros 6) ∧ ¬ Built two three (zeros 5)

/-- The two observed answers impose exactly an exclusive choice of the tokens. -/
theorem feasible_iff_one_token (two three : Bool) :
    feasible two three ↔ ((two = true ∧ three = false) ∨ (two = false ∧ three = true)) := by
  unfold feasible
  simp only [← accepts_exact]
  cases two <;> cases three <;> decide

theorem heldout_forced (two three : Bool) (h : feasible two three) :
    Built two three (zeros 12) ∧ ¬ Built two three (zeros 7) := by
  rcases (feasible_iff_one_token _ _).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [← accepts_exact] <;> decide

inductive Token | pair | triple

def enabled (two three : Bool) : Token → Bool
  | .pair => two
  | .triple => three

/-- The catalogue intersection has no tokens and its union has both, even
    though each feasible world retains exactly one. -/
theorem feasible_catalogue_extremes (t : Token) :
    (¬ ∀ a b, feasible a b → enabled a b t = true) ∧
    (∃ a b, feasible a b ∧ enabled a b t = true) := by
  have pairOnly : feasible true false := (feasible_iff_one_token _ _).2 (Or.inl ⟨rfl,rfl⟩)
  have tripleOnly : feasible false true := (feasible_iff_one_token _ _).2 (Or.inr ⟨rfl,rfl⟩)
  cases t with
  | pair => exact ⟨fun h => Bool.noConfusion (h _ _ tripleOnly), true, false,pairOnly,rfl⟩
  | triple => exact ⟨fun h => Bool.noConfusion (h _ _ pairOnly), false, true,tripleOnly,rfl⟩

/-- The intersection falsely rejects the forced positive, and the union
    falsely accepts the forced negative, if used as exact post models. -/
theorem endpoints_do_not_decide :
    ¬ Built false false (zeros 12) ∧ Built true true (zeros 7) := by
  simp only [← accepts_exact]
  decide

end CSC24.CorrelatedCatalogue
