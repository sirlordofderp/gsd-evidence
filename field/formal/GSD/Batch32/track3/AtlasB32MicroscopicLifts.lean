import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import MarkedWords
import NamedPaths

/-! Exact CEX-003. A single named command flips the visible bit. It either
preserves the unread bit or resets it, without changing any reported future
from any named preparation. Use the previous batch's semantic interfaces. -/
namespace GSD32.MicroscopicLifts

open GSD28.MarkedWords
open GSD28
open Function

abbrev Micro := Bool × Bool
abbrev Lift := Unit → Micro → Micro

def preserve : Lift := fun _ x => (!x.1, x.2)
def erase : Lift := fun _ x => (!x.1, false)
def observed (_ : Unit) (x : Micro) : Bool := x.1
def flip (_ : Unit) (i : Bool) : Bool := !i

def Commutes (s : Lift) : Prop := ∀ a x, (s a x).1 = flip a x.1

private theorem first_after (s : Lift) (hs : Commutes s) (w : List Unit) (x : Micro) :
    (Run s w x).1 = Run flip w x.1 := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change (Run s w (s a x)).1 = Run flip w (flip a x.1)
    rw [ih, hs]

theorem every_named_future (p : Micro) (w : List Unit) (e : Unit) :
    marked preserve id observed p w e = marked erase id observed p w e := by
  exact (first_after preserve (fun _ _ => rfl) w p).trans
    (first_after erase (fun _ _ => rfl) w p).symm

theorem exact_fibers (s : Lift) (hs : Commutes s) (x y : Micro) :
    (agree s observed).r x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    exact (agreeing_iff s observed x y).mp h [] ()
  · intro h
    apply (agreeing_iff s observed x y).mpr
    intro w _e
    change (Run s w x).1 = (Run s w y).1
    rw [first_after s hs, first_after s hs, h]

theorem same_marked_quotient (s : Lift) (hs : Commutes s) :
    ∃ phi : Q s observed → Bool, Bijective phi ∧
      (∀ p, phi (cls s observed p) = p.1) ∧
      (∀ a t, phi (qstep s observed a t) = flip a (phi t)) ∧
      (∀ e t, qread s observed e t = phi t) := by
  let phi : Q s observed → Bool :=
    Quotient.lift Prod.fst (fun x y h => (exact_fibers s hs x y).mp h)
  refine ⟨phi, ⟨?_, ?_⟩, fun _ => rfl, ?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun x y h => Quotient.sound ((exact_fibers s hs x y).mpr h)
  · intro b
    exact ⟨cls s observed (b,false), rfl⟩
  · intro a t
    exact Quotient.inductionOn t (hs a)
  · intro e t
    exact Quotient.inductionOn t (fun _ => rfl)

theorem preserve_bijective : Bijective (preserve ()) := by
  have hl : LeftInverse (preserve ()) (preserve ()) := by decide
  exact ⟨hl.injective, hl.surjective⟩

theorem image_sizes :
    (Finset.univ.image (preserve ())).card = 4 ∧
      (Finset.univ.image (erase ())).card = 2 := by decide

theorem erase_fiber_sizes :
    ∀ i : Bool,
      (Finset.univ.filter (fun x : Micro => erase () x = (i,false))).card = 2 ∧
      (Finset.univ.filter (fun x : Micro => erase () x = (i,true))).card = 0 := by
  decide

/-- A conjugacy would transport injectivity, but erase merges two states.
The explicit image-size obstruction is also calculated above. -/
theorem no_micro_conjugacy :
    ¬ ∃ e : Micro ≃ Micro, ∀ x, e (preserve () x) = erase () (e x) := by
  rintro ⟨e, h⟩
  let a : Micro := (false,false)
  let b : Micro := (false,true)
  have he : erase () a = erase () b := rfl
  have hp : preserve () (e.symm a) = preserve () (e.symm b) := by
    apply e.injective
    simpa [h] using he
  have hab : a = b := by
    simpa using congrArg e (preserve_bijective.1 hp)
  exact (by decide : a ≠ b) hab

theorem attainable_quotient_prices {C : Type} (s : Lift) (hs : Commutes s)
    (price : List Unit → C) (x : Micro) (j : Bool) :
    (fun c => ∃ w, (NamedPaths.run s x w).1 = j ∧ price w = c) =
      (fun c => ∃ w, NamedPaths.run flip x.1 w = j ∧ price w = c) :=
  NamedPaths.quotient_cost s flip Prod.fst hs price id x j

theorem target_class_all_lifts (s : Lift) (hs : Commutes s)
    (x : Micro) (j : Bool) (w : List Unit) :
    (∀ x', x'.1 = x.1 → (NamedPaths.run s x' w).1 = j) ↔
      NamedPaths.run flip x.1 w = j :=
  NamedPaths.all_lifts s flip Prod.fst hs x j w

theorem opposite_class_minimum_unit_cost :
    (∃ w : List Unit, w.length = 1 ∧ NamedPaths.run flip false w = true) ∧
    (∀ w : List Unit, NamedPaths.run flip false w = true → 1 ≤ w.length) := by
  refine ⟨⟨[()], rfl, rfl⟩, ?_⟩
  intro w h
  cases w with
  | nil => contradiction
  | cons _ _ => simp

theorem opposite_hidden_endpoint :
    NamedPaths.run flip false [()] = true ∧
    NamedPaths.run preserve (false,true) [()] = (true,true) ∧
    (∀ w, NamedPaths.run preserve (false,true) w ≠ (true,false)) ∧
    NamedPaths.run erase (false,true) [()] = (true,false) := by
  have keep (w : List Unit) (x : Micro) : (NamedPaths.run preserve x w).2 = x.2 := by
    induction w generalizing x with
    | nil => rfl
    | cons a _w ih => exact ih (preserve a x)
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro w h
  have k := keep w (false,true)
  rw [h] at k
  contradiction

theorem same_fixture_quotients :
    (∃ p : Q preserve observed → Bool, Bijective p ∧
        (∀ i, p (cls preserve observed i) = i.1) ∧
        (∀ a t, p (qstep preserve observed a t) = flip a (p t)) ∧
        (∀ e t, qread preserve observed e t = p t)) ∧
    (∃ p : Q erase observed → Bool, Bijective p ∧
        (∀ i, p (cls erase observed i) = i.1) ∧
        (∀ a t, p (qstep erase observed a t) = flip a (p t)) ∧
        (∀ e t, qread erase observed e t = p t)) :=
  ⟨same_marked_quotient preserve (fun _ _ => rfl), same_marked_quotient erase (fun _ _ => rfl)⟩

end GSD32.MicroscopicLifts
