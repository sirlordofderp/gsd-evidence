import Lean

/- C51/G2: two witnesses for fixed, supplied, deterministic experiments.
Inputs are passive fixture states, not inferred environments. -/
namespace GSD.B22.EndpointTrajectories

/-- After each observation step, flip the second bit if the first bit is true. -/
def obs (d z : Bool) : Nat → Bool
  | 0 => z
  | n + 1 => xor (obs d z n) d

theorem complements (d : Bool) (n : Nat) :
    obs d true n = !(obs d false n) := by
  induction n with
  | zero => rfl
  | succ n ih => cases d <;> simp only [obs, ih] <;> cases obs _ false n <;> rfl

/-- Count of initial bits giving endpoint b, hence twice its fair-input probability. -/
def endpointCount (d b : Bool) (n : Nat) : Nat :=
  (if obs d false n = b then 1 else 0) + (if obs d true n = b then 1 else 0)

theorem all_fair_endpoints (d b : Bool) (n : Nat) :
    endpointCount d b n = 1 := by
  unfold endpointCount
  rw [complements]
  cases obs d false n <;> cases b <;> rfl

theorem path_equal_iff (d z : Bool) (n : Nat) :
    obs d z n = obs d z (n+1) ↔ d = false := by
  simp only [obs]
  cases d <;> cases obs _ z n <;> decide

/-- On the forward n-cycle with a mark at 0, read only AFTER transition;
t=0 is excluded. -/
def marked (n start t : Nat) : Prop := (start+t) % n = 0

theorem sharp_cycle_horizon (n : Nat) (hn : 2 ≤ n) :
    (∀ t, 0 < t → t < n-1 → (¬marked n 0 t ∧ ¬marked n 1 t)) ∧
    (¬marked n 0 (n-1) ∧ marked n 1 (n-1)) := by
  unfold marked
  constructor
  · intro t ht he
    simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega : t<n), Nat.mod_eq_of_lt (by omega : 1+t<n)]
    omega
  · simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega : n-1<n), show 1+(n-1)=n by omega, Nat.mod_self]
    omega

end GSD.B22.EndpointTrajectories
