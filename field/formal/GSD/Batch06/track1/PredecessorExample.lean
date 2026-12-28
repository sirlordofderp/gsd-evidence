import Mathlib.Logic.Equiv.Defs

namespace GSD6.Predecessor
inductive Site where | a | b | c deriving DecidableEq
open Site
def step : Site → Site | a => a | b => b | c => a
def run : Nat → Site → Site | 0,x => x | n+1,x => step (run n x)

private theorem fixed_ab (n : Nat) : run n a = a ∧ run n b = b := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n h => simp [run,h.1,h.2,step]

theorem equal_records_no_global_symmetry :
    (∀ m n : Nat, run m a = run n a ↔ run m b = run n b) ∧
    ¬ ∃ e : Site ≃ Site, e a = b ∧ ∀ x, e (step x) = step (e x) := by
  refine ⟨fun m n => by simp [(fixed_ab m).1,(fixed_ab n).1,(fixed_ab m).2,(fixed_ab n).2],?_⟩
  rintro ⟨e,h,hstep⟩
  have only (x : Site) (eqv : step x = b) : x = b := by cases x <;> simp_all [step]
  have hc : step (e c) = b := (hstep c).symm.trans h
  have impossible : c = a := e.injective ((only _ hc).trans h.symm)
  cases impossible
#print axioms equal_records_no_global_symmetry
end GSD6.Predecessor
