import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace GSD9.RouteSwap
abbrev Pair := Bool × Bool
abbrev Raw := Pair × Pair × Pair
def majority (x y z : Bool) := (x && y) || (y && z) || (z && x)
def observe (r : Raw) (swap : Bool) : Pair :=
  let a := r.1; let b := r.2.1; let c := r.2.2
  (majority a.1 (if swap then b.2 else b.1) c.1,
   majority a.2 (if swap then b.1 else b.2) c.2)
def count (i j : Pair) := (Finset.univ.filter (fun r : Raw =>
  observe r false = i ∧ observe r true = j)).card
def expected (i j : Pair) : Nat :=
  if i=j then (if i.1=i.2 then 12 else 8)
  else if i.1 != j.1 && i.2 != j.2 then (if i.1=i.2 then 0 else 4) else 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem joint_table : ∀ i j, count i j = expected i j := by decide

theorem mixed_fibre (i j : Pair) (h : i.1 ≠ i.2) : 0 < count i j := by
  rw [joint_table]; rcases i with ⟨a,b⟩; rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [expected]
/-- A mixed old output has every possible new outcome. -/
theorem mixed_onto : ∀ j : Pair, ∃ r : Raw, observe r false = (false,true) ∧ observe r true = j := by decide

/-- Every vector of new answers is attainable while both old pairs in every
block are fixed and mixed. No independence assumptions on an encoder. -/
theorem same_old_any_new {d : Nat} (target : Fin d → Pair × Pair) :
    ∃ r : Fin d → Raw × Raw, ∀ i, observe (r i).1 false = (false,true) ∧
      observe (r i).2 false = (false,true) ∧
      (observe (r i).1 true, observe (r i).2 true) = target i := by
  classical
  let w := fun y : Pair => Classical.choose (mixed_onto y)
  have hw : ∀ y, observe (w y) false = (false,true) ∧ observe (w y) true = y :=
    fun y => Classical.choose_spec (mixed_onto y)
  refine ⟨fun i => (w (target i).1, w (target i).2), ?_⟩
  intro i
  exact ⟨(hw _).1,(hw _).1, Prod.ext (hw _).2 (hw _).2⟩

/-- By the preceding theorem the decoder for this fixed old vector must be
surjective if an exact additional helper suffices on every input. -/
theorem helper_bits {d b : Nat} (decode : (Fin b → Bool) → (Fin d → Pair × Pair))
    (h : Function.Surjective decode) : 4*d ≤ b := by
  have hc := Fintype.card_le_of_surjective decode h
  simp [Pair, Fintype.card_fun, Fintype.card_prod] at hc
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
  rw [pow_mul]
  exact hc

end GSD9.RouteSwap
