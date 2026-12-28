import Init.Data.List.Lemmas
import Init.Omega

namespace CSC23.LayeredReadout

variable {α σ κ : Type}
abbrev Prefix (α : Type) (t : Nat) := {w : List α // w.length = t}

inductive Mode | prefixes | terminal

def visible (mode : Mode) (H t suffixLength : Nat) : Prop :=
  match mode with
  | .prefixes => t + suffixLength ≤ H
  | .terminal => t + suffixLength = H

/-- A clocked comparison of two histories at the same layer. -/
def same (mode : Mode) (f : List α → Bool) (H t : Nat) (u v : Prefix α t) : Prop :=
  ∀ z : List α, visible mode H t z.length → f (u.val ++ z) = f (v.val ++ z)

def snoc {t : Nat} (u : Prefix α t) (a : α) : Prefix α (t+1) :=
  ⟨u.val ++ [a], by simp [List.length_append,u.property]⟩

/-- The two signature relations are compatible with advancing to the next layer. -/
theorem same_next (m : Mode) (f : List α → Bool) (H t : Nat) (u v : Prefix α t)
    (a : α) (h : same m f H t u v) : same m f H (t+1) (snoc u a) (snoc v a) := by
  intro z hz
  have hv : visible m H t (a::z).length := by
    cases m <;> simp [visible,List.length_cons] at * <;> omega
  simpa [snoc,List.append_assoc] using h (a::z) hv

def layerRelation (m : Mode) (f : List α → Bool) (H t : Nat) : Setoid (Prefix α t) where
  r := same m f H t
  iseqv := ⟨fun _ _ _ => rfl, fun h z vis => (h z vis).symm,
             fun h j z vis => (h z vis).trans (j z vis)⟩

abbrev Layer (m : Mode) (f : List α → Bool) (H t : Nat) := Quotient (layerRelation m f H t)

def encode (m : Mode) (f : List α → Bool) (H t : Nat) (u : Prefix α t) :
    Layer m f H t := Quotient.mk _ u

/-- Layer states identify exactly the histories with the same licensed signature. -/
theorem layers_equal_iff (m : Mode) (f : List α → Bool) (H t : Nat) (u v : Prefix α t) :
    encode m f H t u = encode m f H t v ↔ same m f H t u v :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def advance (m : Mode) (f : List α → Bool) (H t : Nat) (a : α) :
    Layer m f H t → Layer m f H (t+1) :=
  Quotient.lift (fun u => encode m f H (t+1) (snoc u a))
    (fun u v h => Quotient.sound (same_next m f H t u v a h))

def read (m : Mode) (f : List α → Bool) (H t : Nat) (now : visible m H t 0) :
    Layer m f H t → Bool :=
  Quotient.lift (fun u => f u.val) (fun u v h => by
    change same m f H t u v at h
    simpa using h [] now)

/-- The layer quotient carries correct transitions and reads at licensed endpoints. -/
theorem quotient_realizes_layer (m : Mode) (f : List α → Bool) (H t : Nat)
    (u : Prefix α t) :
    (∀ a, advance m f H t a (encode m f H t u) = encode m f H (t+1) (snoc u a)) ∧
    (∀ now, read m f H t now (encode m f H t u) = f u.val) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Any deterministic predictor from counted state and continuation, with time
    fixed at this layer, assigns distinct states to distinct signatures. -/
theorem distinct_representatives_need_distinct_states
    (m : Mode) (f : List α → Bool) (H t : Nat)
    (state : Prefix α t → σ) (future : σ → List α → Bool)
    (exact : ∀ (u : Prefix α t) (z : List α), visible m H t z.length →
       future (state u) z = f (u.val ++ z))
    (reps : κ → Prefix α t)
    (separate : ∀ i j, same m f H t (reps i) (reps j) → i = j)
    (i j : κ) (eq : state (reps i) = state (reps j)) : i = j := by
  apply separate i j
  intro z hz
  rw [← exact (reps i) z hz, ← exact (reps j) z hz,eq]

/-- Direct word membership for the dictionary consisting of 00 and 11. -/
def pairs : List Bool → Bool
  | [] => true
  | [_] => false
  | a :: b :: z => (a == b) && pairs z

/-- Free concatenation of the two literal tokens 00 and 11. -/
inductive Paired : List Bool → Prop
  | empty : Paired []
  | add (a : Bool) (z : List Bool) : Paired z → Paired (a :: a :: z)

theorem pairs_language_exact (w : List Bool) : pairs w = true ↔ Paired w := by
  constructor
  · intro h
    match w with
    | [] => exact Paired.empty
    | [_] => contradiction
    | a :: b :: z =>
      have hab : a = b := by
        cases a <;> cases b <;> simp [pairs] at *
      subst b
      exact Paired.add a z ((pairs_language_exact z).mp (by simpa [pairs] using h))
  · intro h
    induction h with
    | empty => rfl
    | add a z _ ih => simpa [pairs] using ih

theorem odd_terminal_always_rejects (w : List Bool) (h : w.length % 2 ≠ 0) :
    pairs w = false := by
  match w with
  | [] => exact False.elim (h rfl)
  | [a] => rfl
  | a :: b :: z =>
    have hz : z.length % 2 ≠ 0 := by
      simp [List.length_cons] at h
      omega
    simp [pairs, odd_terminal_always_rejects z hz]

def zeroHistory : Prefix Bool 1 := ⟨[false],rfl⟩
def oneHistory : Prefix Bool 1 := ⟨[true],rfl⟩

/-- The same histories are identical under odd terminal-only reads but not
    under all-prefix reads (common continuation 0 available by depth two). -/
theorem odd_horizon_distinguishes_contracts (H : Nat) (odd : H % 2 ≠ 0) (long : 2 ≤ H) :
    same .terminal pairs H 1 zeroHistory oneHistory ∧
    ¬ same .prefixes pairs H 1 zeroHistory oneHistory := by
  constructor
  · intro z hz
    change 1 + z.length = H at hz
    rw [odd_terminal_always_rejects _ (by simp [zeroHistory,List.length_append]; omega),
        odd_terminal_always_rejects _ (by simp [oneHistory,List.length_append]; omega)]
  · intro h
    have bad := h [false] long
    contradiction

end CSC23.LayeredReadout
