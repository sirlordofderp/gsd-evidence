import Init

/-! Edition 0.1.0, CEX-002: the *same* one named test reads the bit itself.
There is one named command, so its finite words are indexed by their lengths.
A memory label is all the stored state; no later access to the initial bit.
B28 supplies the global existence and uniqueness theorem under closure. -/
namespace GSD30.MarkedBit

/-- State after the unique word of length `n`. -/
def after {X : Type} (step : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => step (after step n x)

def row (step : Bool → Bool) (x : Bool) (n : Nat) : Bool := after step n x

/-- The unchanged test at time zero already reads the whole bit. -/
theorem fixed_mark_discrete (step : Bool → Bool) (x y : Bool) :
    row step x 0 = x ∧ (row step x = row step y ↔ x = y) :=
  ⟨rfl, ⟨fun h => congrFun h 0, fun h => congrArg (row step) h⟩⟩

/-- The instantaneous pairings agree, but one command gives opposite answers
at *each* initial bit. In particular the complete labeled futures differ. -/
theorem same_now_opposite_after_one (x : Bool) :
    row id x 0 = row Bool.not x 0 ∧
    row id x 1 = !(row Bool.not x 1) ∧ row id x ≠ row Bool.not x := by
  refine ⟨rfl, ?_, ?_⟩
  · cases x <;> rfl
  · intro h
    have h₁ := congrFun h 1
    cases x <;> contradiction

/-- A realization must work on both starts, at every allowed word length. -/
def Feasible (L : Type) (step : Bool → Bool) : Prop :=
  ∃ (start : Bool → L) (move : L → L) (read : L → Bool),
    ∀ x n, read (after move n (start x)) = row step x n

/-- Exactly two distinct labels are necessary and sufficient, for either command.
The equivalence applies even to an empty label type or one with unused labels. -/
theorem exact_two_label_minimum (L : Type) (step : Bool → Bool) :
    Feasible L step ↔ ∃ l₀ l₁ : L, l₀ ≠ l₁ := by
  constructor
  · intro ⟨start, _, read, ok⟩
    refine ⟨start false, start true, ?_⟩
    intro h
    exact Bool.noConfusion ((ok false 0).symm.trans ((congrArg read h).trans (ok true 0)))
  · intro ⟨l₀, l₁, hn⟩
    let _ : DecidableEq L := Classical.typeDecidableEq L
    let put : Bool → L := fun b => if b then l₁ else l₀
    let get : L → Bool := fun l => if l = l₁ then true else false
    have retr : ∀ b, get (put b) = b := by intro b; cases b <;> simp [put, get, hn]
    let move : L → L := fun l => put (step (get l))
    refine ⟨put, move, get, ?_⟩
    intro x n
    induction n with
    | zero => exact retr x
    | succ n ih =>
      change get (put (step (get (after move n (put x))))) = step (row step x n)
      rw [retr, ih]

/-- Pointwise uniqueness is unconditional on the *other* requested rows occurring.
B28's global existence-and-uniqueness iff closure result is cited separately. -/
theorem at_most_one_for_requested_row {P F V : Type}
    (B : P → F → V) (sep : ∀ x y, (∀ f, B x f = B y f) → x = y)
    (p : P) (S : F → F) (x y : P)
    (hx : ∀ f, B x f = B p (S f)) (hy : ∀ f, B y f = B p (S f)) :
    x = y := sep x y (fun f => (hx f).trans (hy f).symm)

end GSD30.MarkedBit
