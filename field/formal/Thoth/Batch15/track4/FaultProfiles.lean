import Lean
namespace CSC15.FaultProfiles
-- Each position retains its actual question and an optional admitted bit.
def cost {Q : Type} (predict : Q → Bool) (r : Q × Option Bool) : Nat :=
  match r.2 with
  | none => 0
  | some b => if predict r.1 = b then 0 else 1

def score {Q : Type} (predict : Q → Bool) (t : List (Q × Option Bool)) :=
  t.foldl (fun c r => c + cost predict r) 0

def clipped {Q : Type} (predict : Q → Bool) (e c : Nat) (t : List (Q × Option Bool)) :=
  t.foldl (fun v r => min (e+1) (v + cost predict r)) c

theorem saturated_fold {Q : Type} (predict : Q → Bool) (e c : Nat)
    (t : List (Q × Option Bool)) :
    clipped predict e (min (e+1) c) t =
    min (e+1) (t.foldl (fun v r => v + cost predict r) c) := by
  induction t generalizing c with
  | nil => rfl
  | cons r rs ih =>
    change clipped predict e (min (e+1) (min (e+1) c + cost predict r)) rs = _
    rw [show min (e+1) (min (e+1) c + cost predict r) = min (e+1) (c+cost predict r) by omega]
    exact ih (c+cost predict r)

theorem same_budget_decision {Q : Type} (p : Q → Bool) (e : Nat) (t : List (Q × Option Bool)) :
    clipped p e 0 t ≤ e ↔ score p t ≤ e := by
  have h := saturated_fold p e 0 t
  simp [score] at *
  omega

def receipt (b : Bool) : Unit × Option Bool := ((),some b)
def alive (t : List (Unit × Option Bool)) (b : Bool) := score (fun _ => b) t ≤ 1

theorem survivors_insufficient :
    (∀ b, alive [receipt false] b ↔ alive [receipt true] b) ∧
    ¬alive [receipt false, receipt false] true ∧ alive [receipt true,receipt false] true := by
  unfold alive score cost receipt
  decide

def adaptiveTrace (world firstFlip : Bool) : List Bool :=
  let first := Bool.xor world firstFlip
  [first,first,first]

theorem adaptive_alias :
    adaptiveTrace false false = [false,false,false] ∧
    adaptiveTrace true false = [true,true,true] ∧
    adaptiveTrace true true = adaptiveTrace false false := by decide
end CSC15.FaultProfiles
