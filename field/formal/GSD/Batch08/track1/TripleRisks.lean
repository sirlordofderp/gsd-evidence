import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace GSD8.TripleRisks
abbrev Triple := Bool × Bool × Bool
def first (s : Triple) := s.1
def second (s : Triple) := s.2.1
def majority (s : Triple) := (s.1 && s.2.1) || (s.1 && s.2.2) || (s.2.1 && s.2.2)
def primaryErrors := (Finset.univ.filter (fun s : Triple => first s ≠ majority s)).card
def withinErrors (guess : Bool → Bool) :=
  (Finset.univ.filter (fun s : Triple => guess (majority s) ≠ xor (first s) (second s))).card
def acrossTable (m n z : Bool) :=
  (Finset.univ.filter (fun s : Triple × Triple =>
     majority s.1 = m ∧ majority s.2 = n ∧ xor (first s.1) (first s.2) = z)).card

theorem single_error : primaryErrors = 2 := by decide

theorem same_cell (f : Bool → Bool) : withinErrors f = 4 := by
  have h : f = (fun b => if b then f true else f false) := by funext b; cases b <;> rfl
  rw [h]; cases f true <;> cases f false <;> decide

theorem across_counts : ∀ m n z, acrossTable m n z = if xor m n = z then 10 else 6 := by decide

/-- Errors among the sixteen equally likely completions of each pair of cell outputs.
Consequently the unconditioned two-cell best error is 4*6 / 64 = 3/8. -/
theorem optimal_across (m n : Bool) :
    acrossTable m n (!(xor m n)) = 6 ∧ ∀ g : Bool, 6 ≤ acrossTable m n (!g) := by
  cases m <;> cases n <;> decide

end GSD8.TripleRisks
