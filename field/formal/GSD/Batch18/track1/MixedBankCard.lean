import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace GSD18.MixedBankCard
abbrev World := Bool × Bool × Bool
def swap (x : World) : World := (x.1,x.2.2,x.2.1)
def first (x : World) := x.1
def second (x : World) := x.2.1

/-- Execution of the only named action n times, including zero. -/
def after {S : Type*} (u : S → S) (x : S) : ℕ → S
  | 0 => x
  | n+1 => u (after u x n)

/-- Exact answers after every legal word; the register need not encode the
logical endpoint in a specific canonical way after an update. -/
def LeftOK (L : Type*) := ∃ (enc : World → L) (u : L → L) (read : L → Bool),
  ∀ x n, read (after u (enc x) n) = first (after swap x n)
def RightOK (L : Type*) := ∃ (enc : World → L) (read : L → Bool),
  ∀ x, read (enc x) = second x
def JointOK (L : Type*) := ∃ (enc : World → L) (u : L → L) (read : L → Bool × Bool),
  ∀ x n, read (after u (enc x) n) = (first (after swap x n),second (after swap x n))

theorem separate_attainment : LeftOK Bool ∧ RightOK Bool := by
  refine ⟨⟨first,id,id,?_⟩, ⟨second,id,fun _ => rfl⟩⟩
  intro x n
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem separate_lower {L : Type*} [Fintype L] (h : LeftOK L ∨ RightOK L) :
    2 ≤ Fintype.card L := by
  rcases h with ⟨e,u,r,h⟩ | ⟨e,r,h⟩
  · let f : Bool → L := fun b => e (b,false,false)
    have hf : Function.LeftInverse r f := fun b => h (b,false,false) 0
    simpa using Fintype.card_le_of_injective f hf.injective
  · let f : Bool → L := fun b => e (false,b,false)
    have hf : Function.LeftInverse r f := fun b => h (false,b,false)
    simpa using Fintype.card_le_of_injective f hf.injective

theorem joint_lower {L : Type*} [Fintype L] (h : JointOK L) : 8 ≤ Fintype.card L := by
  rcases h with ⟨e,u,r,h⟩
  let decode : L → World := fun l => ((r l).1,(r l).2,(r (u l)).2)
  have hf : Function.LeftInverse decode e := by
    intro x
    have h0 : r (e x) = (x.1,x.2.1) := h x 0
    have h1 : r (u (e x)) = (x.1,x.2.2) := h x 1
    simp [decode,h0,h1]
  simpa [World] using Fintype.card_le_of_injective e hf.injective

theorem joint_attainment : JointOK World ∧ Fintype.card World = 8 := by
  refine ⟨⟨id,swap,fun x => (first x,second x),fun _ _ => rfl⟩,?_⟩
  decide
end GSD18.MixedBankCard
