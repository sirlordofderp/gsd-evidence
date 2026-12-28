import Mathlib.Tactic

namespace GSD10.LatchRate

def clock : ℕ → Bool
  | 0 => false
  | n+1 => !(clock n)

def allowed (expensive : Bool) (r : ℕ) : Prop := clock r = expensive
def price (expensive : Bool) (r : ℕ) := if expensive then 2*r else r

theorem even_phase (k : ℕ) : clock (2*k)=false := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [Nat.mul_succ,clock] using ih

theorem odd_phase (k : ℕ) : clock (2*k+1)=true := by simp [clock,even_phase]

theorem exact_even (k c : ℕ) :
    (∃ e, allowed e (2*k) ∧ price e (2*k)=c) ↔ c=2*k := by
  simp [allowed,price,even_phase,eq_comm]

theorem exact_odd (k c : ℕ) :
    (∃ e, allowed e (2*k+1) ∧ price e (2*k+1)=c) ↔ c=2*(2*k+1) := by
  simp [allowed,price,odd_phase,eq_comm]

end GSD10.LatchRate
