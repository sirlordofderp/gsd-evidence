import Lean

namespace Fallback.ChargeIdentity

-- Some carries the exact issued name (tagged for alternative requests);
-- None is a refusal.  Each round uses a single request type.
def readH {W : Type} : Nat → List W → List (Option W)
  | 0, _ => []
  | n+1, [] => none :: readH n []
  | n+1, x::xs => some x :: readH n xs

theorem prefix_exact {W : Type} (h : Nat) (xs ys : List W) :
    readH h xs = readH h ys ↔ xs.take h = ys.take h := by
  induction h generalizing xs ys with
  | zero => simp [readH]
  | succ h ih =>
    cases xs <;> cases ys <;> simp [readH,List.take,ih]

def alternative {U V : Type} : Nat → List U → List V → List (Option (Sum U V))
  | 0, _, _ => []
  | h+1, u::us, vs => some (.inl u) :: alternative h us vs
  | h+1, [], v::vs => some (.inr v) :: alternative h [] vs
  | h+1, [], [] => none :: alternative h [] []

def compound {U V : Type} : Nat → List U → List V → List (Option (U × V))
  | 0, _, _ => []
  | h+1, u::us, v::vs => some (u,v) :: compound h us vs
  | h+1, us, vs => none :: compound h us vs

def merged {U V : Type} (a : List U) (b : List V) : List (Sum U V) :=
  a.map Sum.inl ++ b.map Sum.inr

theorem alternative_trace {U V : Type} (h : Nat) (a : List U) (b : List V) :
    alternative h a b = readH h (merged a b) := by
  induction h generalizing a b with
  | zero => rfl
  | succ h ih =>
    cases a <;> cases b <;> simp [alternative,merged,readH,ih]

theorem compound_trace {U V : Type} (h : Nat) (a : List U) (b : List V) :
    compound h a b = readH h (List.zip a b) := by
  induction h generalizing a b with
  | zero => rfl
  | succ h ih =>
    cases a <;> cases b <;> simp [compound,List.zip,List.zipWith,readH,ih]

theorem alternative_key {U V : Type} (h : Nat) (a c : List U) (b d : List V) :
    alternative h a b = alternative h c d ↔ (merged a b).take h = (merged c d).take h := by
  rw [alternative_trace,alternative_trace,prefix_exact]

theorem compound_key {U V : Type} (h : Nat) (a c : List U) (b d : List V) :
    compound h a b = compound h c d ↔ (a.zip b).take h = (c.zip d).take h := by
  rw [compound_trace,compound_trace,prefix_exact]

end Fallback.ChargeIdentity

#print axioms Fallback.ChargeIdentity.prefix_exact
#print axioms Fallback.ChargeIdentity.alternative_trace
#print axioms Fallback.ChargeIdentity.compound_trace
#print axioms Fallback.ChargeIdentity.alternative_key
#print axioms Fallback.ChargeIdentity.compound_key
