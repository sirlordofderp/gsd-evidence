import Lean

/- B02 C02. Source transitions from ucf_fallback_02/learning_c02/control.py
   FIXED, including refusal preserving the state for the total contract. -/
namespace Fallback.TypedObserver

inductive S | x | y | z | u | v deriving DecidableEq
inductive A | probe | advance deriving DecidableEq
inductive O | zero | one | moved | refused deriving DecidableEq

def step : S → A → Option (O × S)
  | .x,.probe => some (.zero,.x)
  | .z,.probe => some (.one,.z)
  | .u,.advance => some (.moved,.x)
  | .v,.advance => some (.moved,.z)
  | _,_ => none

def total (s : S) (a : A) : O × S := (step s a).getD (.refused,s)

def weak (s t : S) : Prop :=
  ∀ a o o' r r', step s a = some (o,r) → step t a = some (o',r') → o = o'

theorem weak_nontransitive : weak .x .y ∧ weak .y .z ∧ ¬weak .x .z := by
  constructor
  · intro a o o' r r' _ h; cases a <;> contradiction
  constructor
  · intro a o o' r r' h _; cases a <;> contradiction
  · intro h; exact O.noConfusion (h A.probe _ _ _ _ rfl rfl)

-- A total-valued table suffices on promised rows; no assertion it can
-- identify when an input is permitted absent a separate external gate.
def PartialOK (enc : S → Q) (run : Q → A → O × Q) :=
  ∀ s a o t, step s a = some (o,t) → run (enc s) a = (o,enc t)

def partialEnc : S → Bool | .z | .v => true | _ => false
def partialRun : Bool → A → O × Bool
  | false,.probe => (.zero,false)
  | true,.probe => (.one,true)
  | b,.advance => (.moved,b)

theorem partial_upper : PartialOK partialEnc partialRun := by
  intro s a o t h; cases s <;> cases a <;> simp [step] at h <;>
    rcases h with ⟨rfl,rfl⟩ <;> rfl

theorem partial_lower (enc : S → Q) (run : Q → A → O × Q) (h : PartialOK enc run) :
    enc .x ≠ enc .z := by
  intro e
  have hx := congrArg Prod.fst (h .x .probe _ _ rfl)
  have hz := congrArg Prod.fst (h .z .probe _ _ rfl)
  rw [e] at hx
  exact O.noConfusion (hx.symm.trans hz)

def TotalOK (enc : S → Q) (run : Q → A → O × Q) :=
  ∀ s a, run (enc s) a = ((total s a).1, enc (total s a).2)

theorem total_upper : TotalOK id total := by intro s a; rfl

def trace {Q : Type _} (run : Q → A → O × Q) : Q → List A → List O
  | _, [] => []
  | s, a::as => (run s a).1 :: trace run (run s a).2 as

theorem trace_preserved (enc : S → Q) (run : Q → A → O × Q) (h : TotalOK enc run)
    (s : S) (w : List A) : trace run (enc s) w = trace total s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a as ih => simp only [trace, h s a, ih]

def sig {Q : Type _} (run : Q → A → O × Q) (q : Q) :=
  (trace run q [.probe], trace run q [.advance,.probe])

theorem sig_distinguishes (s t : S) : sig total s = sig total t → s = t := by
  cases s <;> cases t <;> decide

theorem total_lower (enc : S → Q) (run : Q → A → O × Q) (h : TotalOK enc run)
    (s t : S) (e : enc s = enc t) : s = t := by
  have invariant (v : S) : sig run (enc v) = sig total v := by
    simp only [sig,trace_preserved enc run h]
  apply sig_distinguishes
  rw [←invariant s, ←invariant t, e]

-- Completing absent rows as refusal is a semantic change even though
-- all legally promised rows coincide under the two contracts.
theorem advance_requires_future_probe :
    trace total .u [.advance] = trace total .v [.advance] ∧
    trace total .u [.advance,.probe] ≠ trace total .v [.advance,.probe] := by decide

end Fallback.TypedObserver

#print axioms Fallback.TypedObserver.partial_upper
#print axioms Fallback.TypedObserver.partial_lower
#print axioms Fallback.TypedObserver.total_upper
#print axioms Fallback.TypedObserver.total_lower
#print axioms Fallback.TypedObserver.trace_preserved
