import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
namespace GSD7.Reset
variable {I : Type} [Fintype I] [DecidableEq I]
/-- Pair (i,false) is reset to (i,true); everything else is fixed. -/
def localStep (a : I) (s : I × Bool) : I × Bool := (s.1, s.2 || decide (s.1=a))
def doLocal : List I → I × Bool → I × Bool
| [], s => s
| a::w, s => doLocal w (localStep a s)
def reset (s : I × Bool) : I × Bool := (s.1,true)
def doAug : List (Option I) → I × Bool → I × Bool
| [], s => s
| none::w,s => doAug w (reset s)
| some a::w,s => doAug w (localStep a s)

private theorem trace (w : List I) (s : I × Bool) :
  doLocal w s = (s.1, s.2 || decide (s.1 ∈ w)) := by
  induction w generalizing s with
  | nil => simp [doLocal]
  | cons a w ih =>
    rw [doLocal,ih]
    simp [localStep,Bool.or_assoc,List.mem_cons]

theorem local_minimum :
    (∃ w : List I, doLocal w = reset ∧ w.length = Fintype.card I) ∧
    ∀ w : List I, doLocal w = reset → Fintype.card I ≤ w.length := by
  classical
  constructor
  · refine ⟨(Finset.univ : Finset I).toList,?_,by simp⟩
    funext s; rw [trace]; simp [reset]
  · intro w hw
    have incl : (Finset.univ : Finset I) ⊆ w.toFinset := by
      intro i _
      have eq := congrArg Prod.snd (congrFun hw (i,false))
      simpa [trace,reset] using eq
    simpa using (Finset.card_le_card incl).trans w.toFinset_card_le

theorem augmented_minimum [Nonempty I] :
    doAug [none] = (reset : I × Bool → _) ∧
    ∀ w : List (Option I), doAug w = reset → 1 ≤ w.length := by
  refine ⟨rfl,?_⟩
  intro w hw
  cases w with
  | nil =>
    obtain ⟨i⟩ := ‹Nonempty I›
    have e := congrArg Prod.snd (congrFun hw (i,false))
    contradiction
  | cons => simp

end GSD7.Reset
