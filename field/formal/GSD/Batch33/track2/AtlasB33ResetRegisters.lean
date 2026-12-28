import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! BRG-062: inverse caveats in the exact classical, one-step, full-visible contract.
There is a fixed permutation per named letter and one fixed decoder for depths 0 and 1. -/
namespace GSD33.ResetRegisters

/-- All initial states and all words of length at most one are tested. -/
structure Realizes {A L : Type} (logical : A → Bool → Bool) where
  encode : Bool → L
  read : L → Bool
  step : A → Equiv.Perm L
  now : ∀ b, read (encode b) = b
  later : ∀ a b, read (step a (encode b)) = logical a b

def one : Unit → Bool → Bool := fun _ _ => false
def both : Bool → Bool → Bool := fun a _ => a

theorem common_rank_one_letter : one () = both false ∧
    Set.range (one ()) = {false} := by
  constructor
  · rfl
  · ext b
    constructor
    · rintro ⟨x,rfl⟩; rfl
    · intro h; exact ⟨false,h.symm⟩

def swapStep : Option Bool → Option Bool
  | none => none
  | some x => some (!x)

def cycleStep : Option Bool → Option Bool
  | none => some true
  | some true => some false
  | some false => none

def swapPerm : Equiv.Perm (Option Bool) where
  toFun := swapStep
  invFun := swapStep
  left_inv := by decide
  right_inv := by decide

def cyclePerm : Equiv.Perm (Option Bool) where
  toFun := cycleStep
  invFun := fun x => cycleStep (cycleStep x)
  left_inv := by decide
  right_inv := by decide

def start : Bool → Option Bool
  | false => none
  | true => some false

def decode : Option Bool → Bool
  | some false => true
  | _ => false

def swapRegister : @Realizes Unit (Option Bool) one where
  encode := start
  read := decode
  step := fun _ => swapPerm
  now := by decide
  later := by decide

def cycleRegister : @Realizes Unit (Option Bool) one where
  encode := start
  read := decode
  step := fun _ => cyclePerm
  now := by decide
  later := by decide

/-- A reached reset image from each initial state, and the initial true state,
are three different labels. -/
theorem one_minimum_lower {L : Type} [Fintype L]
    (m : @Realizes Unit L one) : 3 ≤ Fintype.card L := by
  let pack : Option Bool → L
    | none => m.encode true
    | some b => m.step () (m.encode b)
  have inj : Function.Injective pack := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some b =>
        have k := congrArg m.read h
        change m.read (m.encode true) = m.read (m.step () (m.encode b)) at k
        simp [m.now,m.later,one] at k
    | some b =>
      cases j with
      | none =>
        have k := congrArg m.read h
        change m.read (m.step () (m.encode b)) = m.read (m.encode true) at k
        simp [m.now,m.later,one] at k
      | some c =>
        have k := congrArg m.read ((m.step ()).injective h)
        simp only [m.now] at k
        exact congrArg some k
  simpa using Fintype.card_le_of_injective pack inj

theorem one_minimum_attained : Fintype.card (Option Bool) = 3 ∧
    (∀ b, swapRegister.read (swapRegister.step () (swapRegister.encode b)) = false) ∧
    (∀ b, cycleRegister.read (cycleRegister.step () (cycleRegister.encode b)) = false) :=
  ⟨by decide, swapRegister.later (), cycleRegister.later ()⟩

/-- The two permutations cannot be related by *any* relabeling, including
ones which ignore the initial states and decoder: only the first squares to identity. -/
theorem optimal_implementations_not_conjugate :
    ¬ ∃ e : Equiv.Perm (Option Bool), ∀ x, e (swapPerm x) = cyclePerm (e x) := by
  rintro ⟨e, h⟩
  obtain ⟨x,hx⟩ := e.surjective none
  have k : cyclePerm (cyclePerm (e x)) = e x := by
    rw [← h, ← h]; exact congrArg e (swapPerm.left_inv x)
  rw [hx] at k
  contradiction

/-- With both named resets, the applied command is readable from the output
and reversibility preserves which of the two distinct initial labels was used. -/
theorem both_minimum_lower {L : Type} [Fintype L]
    (m : @Realizes Bool L both) : 4 ≤ Fintype.card L := by
  let pack : Bool × Bool → L := fun q => m.step q.1 (m.encode q.2)
  have inj : Function.Injective pack := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have ab := congrArg m.read h
    change m.read (m.step a (m.encode i)) = m.read (m.step b (m.encode j)) at ab
    simp only [m.later,both] at ab
    subst b
    have ij := congrArg m.read ((m.step a).injective h)
    simp only [m.now] at ij
    subst j; rfl
  simpa using Fintype.card_le_of_injective pack inj

def pairPerm (a : Bool) : Equiv.Perm (Bool × Bool) where
  toFun := fun q => (xor a q.2,q.1)
  invFun := fun q => (q.2,xor a q.1)
  left_inv := by cases a <;> decide
  right_inv := by cases a <;> decide

def bothRegister : @Realizes Bool (Bool × Bool) both where
  encode := fun b => (b,false)
  read := Prod.fst
  step := pairPerm
  now := by decide
  later := by decide

theorem both_minimum_attained : Fintype.card (Bool × Bool) = 4 ∧
    (∀ a b, bothRegister.read (bothRegister.step a (bothRegister.encode b)) = a) :=
  ⟨by decide, bothRegister.later⟩

end GSD33.ResetRegisters
