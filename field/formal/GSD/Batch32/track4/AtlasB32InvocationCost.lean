import NamedPaths
import Mathlib.Data.Nat.ModEq

/-! CEX-005: explicit finite unary actions, positive named words,
unit invocation cost unless a hidden-layer price is expressly declared. -/
namespace GSD32.InvocationCost
open GSD28.NamedPaths

abbrev Cycle (n : Nat) := Fin (n+3)
def start (n : Nat) : Cycle n := ⟨0, by omega⟩
def last (n : Nat) : Cycle n := ⟨n+2, by omega⟩

def Cheapest {A X : Type} (T : A → X → X) (x y : X)
    (price : List A → Nat) (d : Nat) : Prop :=
  (∃ w, run T x w = y ∧ price w = d) ∧ (∀ w, run T x w = y → d ≤ price w)

abbrev UnitMinimum {A X : Type} (T : A → X → X) (x y : X) (d : Nat) : Prop :=
  Cheapest T x y List.length d

/-- These are named endpoints, not just maxima over unspecified pairs. -/
theorem fixed_endpoint_gap (n : Nat) :
    UnitMinimum (@singles n) (start n) (last n) (n+2) ∧
    UnitMinimum (@shifts n) (start n) (last n) 1 := by
  have hit : cycleShift (n+2) (start n) = last n := by
    apply Fin.ext
    change (0 + (n+2)) % (n+3) = n+2
    simpa only [Nat.zero_add] using Nat.mod_eq_of_lt (show n+2 < n+3 by omega)
  have different : start n ≠ last n := fun h => by
    have v : 0 = n+2 := congrArg Fin.val h
    omega
  constructor
  · constructor
    · obtain ⟨w, hw, hs⟩ := single_realizes (n:=n) (n+2)
      exact ⟨w, (hs _).trans hit, hw⟩
    · intro w hw
      rw [single_word] at hw
      have v : w.length % (n+3) = n+2 := by
        simpa [cycleShift, start, last] using congrArg Fin.val hw
      by_cases hs : w.length < n+3
      · rw [Nat.mod_eq_of_lt hs] at v
        omega
      · omega
  · constructor
    · exact ⟨[⟨n+1, by omega⟩], hit, rfl⟩
    · intro w hw; cases w with
      | nil => exact (different hw).elim
      | cons => simp

/-- A denominator of exactly one is attained, and the numerator exceeds
any prescribed finite factor. No computational search is involved. -/
theorem unbounded_factor (bound : Nat) :
    ∃ n a b : Nat, UnitMinimum (@singles n) (start n) (last n) a ∧
      UnitMinimum (@shifts n) (start n) (last n) b ∧ b = 1 ∧ bound * b < a := by
  exact ⟨bound, bound+2, 1, (fixed_endpoint_gap bound).1,
    (fixed_endpoint_gap bound).2, rfl, by omega⟩

/-- Empty words make identity readout already separating, for both menus. -/
theorem identity_readout_discrete (n : Nat) (x y : Cycle n) :
    ((∀ w, run singles x w = run singles y w) ↔ x = y) ∧
    ((∀ w, run shifts x w = run shifts y w) ↔ x = y) := by
  exact ⟨⟨fun h => h [], fun h => h ▸ fun _ => rfl⟩,
    ⟨fun h => h [], fun h => h ▸ fun _ => rfl⟩⟩

/-- none is a named identity; some y is the constant ending at y.
The comparison menu is all translations, with explicit shift-zero identity. -/
def paddedConstants {n : Nat} : Option (Cycle n) → Cycle n → Cycle n
  | none => id
  | some y => fun _ => y

def allShifts {n : Nat} (a : Cycle n) : Cycle n → Cycle n := cycleShift a.val

/-- The entire single-point distance matrix in both menus has zero diagonal
and off-diagonal one, including the empty-word minimum on the diagonal. -/
theorem same_one_port_matrix (n : Nat) (x y : Cycle n) :
    UnitMinimum (@allShifts n) x y (if x = y then 0 else 1) ∧
    UnitMinimum (@paddedConstants n) x y (if x = y then 0 else 1) := by
  by_cases e : x = y
  · subst y
    simp only [if_pos rfl]
    exact ⟨⟨⟨[], rfl, rfl⟩, fun _ _ => Nat.zero_le _⟩,
      ⟨⟨[], rfl, rfl⟩, fun _ _ => Nat.zero_le _⟩⟩
  · simp only [if_neg e]
    obtain ⟨k, hk, hs⟩ := offset_to_target x y
    have lower {A : Type} (T : A → Cycle n → Cycle n) (w : List A)
        (hw : run T x w = y) : 1 ≤ w.length := by
      cases w with
      | nil => exact (e hw).elim
      | cons => simp
    exact ⟨⟨⟨[⟨k, by omega⟩], hs, rfl⟩, lower _⟩,
      ⟨⟨[some y], rfl, rfl⟩, lower _⟩⟩

private theorem shift_injective {n : Nat} (k : Nat) :
    Function.Injective (@cycleShift n k) := by
  intro x y eq
  have h : x.val+k ≡ y.val+k [MOD n+3] := congrArg Fin.val eq
  have hh := Nat.ModEq.add_right_cancel' k h
  apply Fin.ext
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using hh

/-- For the same distinct input pair, a named constant merges the two;
not even a longer common word of translations can do that. -/
theorem common_merge_boundary (n : Nat) (x z target : Cycle n) (different : x ≠ z) :
    (∃ w : List (Option (Cycle n)), w.length = 1 ∧
      run paddedConstants x w = target ∧ run paddedConstants z w = target) ∧
    (∀ w : List (Cycle n), run allShifts x w ≠ run allShifts z w) := by
  refine ⟨⟨[some target], rfl, rfl, rfl⟩, ?_⟩
  have injective (w : List (Cycle n)) :
      Function.Injective (fun u => run allShifts u w) := by
    induction w with
    | nil => exact fun _ _ e => e
    | cons a _w ih => exact ih.comp (shift_injective a.val)
  intro w eq
  exact different (injective w eq)

def hiddenFlip (_ : Unit) (s : Bool × Bool) : Bool × Bool := (!s.1,s.2)
def observedFlip (_ : Unit) (x : Bool) : Bool := !x
def layerPrice (hidden : Bool) (w : List Unit) : Nat := w.length * (if hidden then 2 else 1)

def VisiblePriceMinimum (hidden : Bool) (d : Nat) : Prop :=
  (∃ w, (run hiddenFlip (false,hidden) w).1 = true ∧ layerPrice hidden w = d) ∧
  (∀ w, (run hiddenFlip (false,hidden) w).1 = true → d ≤ layerPrice hidden w)

/-- The example is exactly two bijective copies of the same flip, not an
irreversible reset. One visible path has two different exact minimum costs. -/
theorem hidden_flip_price :
    (∀ a s, (hiddenFlip a s).1 = observedFlip a s.1) ∧
    VisiblePriceMinimum false 1 ∧ VisiblePriceMinimum true 2 ∧
    ¬ ∃ d, VisiblePriceMinimum false d ∧ VisiblePriceMinimum true d := by
  have h (p : Bool) : VisiblePriceMinimum p (if p then 2 else 1) := by
    refine ⟨⟨[()], rfl, by cases p <;> rfl⟩, ?_⟩
    intro w hw
    cases w with
    | nil => contradiction
    | cons a w => cases p <;> simp [layerPrice]
  refine ⟨fun _ _ => rfl, h false, h true, ?_⟩
  intro ex
  obtain ⟨d,lo,hi⟩ := ex
  obtain ⟨w,hw,hc⟩ := hi.1
  have gt : 2 ≤ d := hc ▸ (h true).2 w hw
  have lt : d ≤ 1 := lo.2 [()] rfl
  omega

end GSD32.InvocationCost
