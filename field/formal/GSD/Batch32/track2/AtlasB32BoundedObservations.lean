import Mathlib.Data.Setoid.Basic

/-! CEX-004. A quotient of finite-horizon responses is not in general a
stationary quotient under the true state update. The valid universal map
spends one unit of horizon. In the second example, absent queries are not
answers: ignoring which queries are legal need not give an equivalence. -/
namespace GSD32.BoundedObservations

variable {A X O : Type}

/-- Execute the named commands in order. -/
def run (step : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => run step w (step a x)

/-- Equality of responses to *all* words through the given horizon. -/
def bounded (step : A → X → X) (out : X → O) (h : Nat) : Setoid X where
  r x y := ∀ w : List A, w.length ≤ h → out (run step w x) = out (run step w y)
  iseqv := ⟨fun _ _ _ => rfl, fun r w hw => (r w hw).symm,
    fun r s w hw => (r w hw).trans (s w hw)⟩

abbrev Cut (step : A → X → X) (out : X → O) (h : Nat) :=
  Quotient (bounded step out h)

def nextCut (step : A → X → X) (out : X → O) (h : Nat) (a : A) :
    Cut step out (h+1) → Cut step out h :=
  Quotient.lift (fun x => Quotient.mk (bounded step out h) (step a x))
    (fun _ _ r => Quotient.sound (fun w hw => r (a :: w) (Nat.succ_le_succ hw)))

theorem next_cut_on_class (step : A → X → X) (out : X → O) (h : Nat) (a : A) (x : X) :
    nextCut step out h a (Quotient.mk (bounded step out (h+1)) x) =
      Quotient.mk (bounded step out h) (step a x) := rfl

def circleStep (_ : Unit) (x : Fin 4) : Fin 4 := x + 1
def circleRead (x : Fin 4) : Bool := decide (x = 0)
def firstVector (x : Fin 4) : Bool × Bool := (circleRead x, circleRead (circleStep () x))

theorem four_cycle_vectors :
    (circleStep () 0, circleStep () 1, circleStep () 2, circleStep () 3) = (1, 2, 3, 0) ∧
    firstVector 1 = (false,false) ∧ firstVector 2 = (false,false) ∧
    firstVector 3 = (false,true) := by decide

private theorem vector_iff (x y : Fin 4) :
    (bounded circleStep circleRead 1).r x y ↔ firstVector x = firstVector y := by
  constructor
  · intro h
    exact Prod.ext (h [] (by decide)) (h [()] (by decide))
  · intro h w hw
    cases w with
    | nil => exact congrArg Prod.fst h
    | cons a w =>
      cases a
      have hn : w.length ≤ 0 := Nat.le_of_succ_le_succ hw
      have he : w.length = 0 := Nat.eq_zero_of_le_zero hn
      cases w with
      | nil => exact congrArg Prod.snd h
      | cons b tail => contradiction

theorem four_cycle_not_invariant :
    (bounded circleStep circleRead 1).r 1 2 ∧
      ¬ (bounded circleStep circleRead 1).r (circleStep () 1) (circleStep () 2) := by
  refine ⟨(vector_iff _ _).2 (four_cycle_vectors.2.1.trans four_cycle_vectors.2.2.1.symm), ?_⟩
  intro h
  have he := (vector_iff _ _).1 h
  have h₁ : circleStep () 1 = 2 := congrArg (fun x : Fin 4 × Fin 4 × Fin 4 × Fin 4 => x.2.1) four_cycle_vectors.1
  have h₂ : circleStep () 2 = 3 := congrArg (fun x : Fin 4 × Fin 4 × Fin 4 × Fin 4 => x.2.2.1) four_cycle_vectors.1
  rw [h₁, h₂, four_cycle_vectors.2.2.1, four_cycle_vectors.2.2.2] at he
  contradiction

theorem four_cycle_no_same_cut_successor :
    ¬ ∃ f : Cut circleStep circleRead 1 → Cut circleStep circleRead 1,
      ∀ x : Fin 4, f (Quotient.mk (bounded circleStep circleRead 1) x) =
        Quotient.mk (bounded circleStep circleRead 1) (circleStep () x) := by
  rintro ⟨f, hf⟩
  have hs := congrArg f (Quotient.sound four_cycle_not_invariant.1)
  rw [hf 1, hf 2] at hs
  exact four_cycle_not_invariant.2 (Quotient.exact hs)

/-- A query is legal iff its table entry is present. The loose comparison
checks only questions present at both states. -/
def commonAgrees {S Q V : Type} (ans : S → Q → Option V) (x y : S) : Prop :=
  ∀ q u v, ans x q = some u → ans y q = some v → u = v

def legal {S Q V : Type} (ans : S → Q → Option V) (x : S) (q : Q) : Prop :=
  ∃ answer, ans x q = some answer

/-- Equality of partial observations includes legal-query domains. It is
not a claim of closure of a partial transition grammar under commands. -/
theorem exact_partial_compare {S Q V : Type} (ans : S → Q → Option V) (x y : S) :
    ans x = ans y ↔ (∀ q, legal ans x q ↔ legal ans y q) ∧ commonAgrees ans x y := by
  constructor
  · intro h
    refine ⟨fun q => ?_, fun q u v hx hy => ?_⟩
    · unfold legal
      rw [h]
    · rw [h, hy] at hx
      exact (Option.some.inj hx).symm
  · rintro ⟨domains, agrees⟩
    funext q
    cases hx : ans x q with
    | none =>
      cases hy : ans y q with
      | none => rfl
      | some v =>
        obtain ⟨a, ha⟩ := (domains q).2 ⟨v,hy⟩
        rw [hx] at ha
        contradiction
    | some u =>
      obtain ⟨v, hv⟩ := (domains q).1 ⟨u,hx⟩
      rw [hv, agrees q u v hx hv]

inductive Pt | a | b | c
inductive Ask | q | r

def partialTable : Pt → Ask → Option Bool
  | .a, .q => some false
  | .b, .r => some false
  | .c, .q => some true
  | _, _ => none

theorem common_legal_not_transitive :
    commonAgrees partialTable .a .b ∧ commonAgrees partialTable .b .c ∧
      ¬ commonAgrees partialTable .a .c := by
  refine ⟨?_, ?_, ?_⟩
  · intro q _ _ h₁ h₂; cases q <;> contradiction
  · intro q _ _ h₁ h₂; cases q <;> contradiction
  · intro h; exact Bool.noConfusion (h .q false true rfl rfl)

end GSD32.BoundedObservations
