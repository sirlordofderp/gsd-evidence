import Mathlib.Data.Fin.Basic
namespace GSD8.PeriodicLesson
def affine (a b : Fin 7) (x : Nat) : Nat := (a.val*x+b.val)%7
def pilot (f : Nat → Nat) := f 0 = 3 ∧ f 1 = 1
def taught (f : Nat → Nat) := pilot f ∧ f 2 = 5 ∧ f 3 = 6
def periodic (p : Nat) (t : Nat → Nat) (x : Nat) := t (x%p)
def table (x : Nat) : Nat := if x = 0 then 3 else if x = 1 then 1 else if x = 2 then 5 else 6
theorem pilot_ambiguous : pilot (affine 5 3) ∧ pilot (periodic 2 table) ∧
    pilot (periodic 4 table) ∧ affine 5 3 2 ≠ periodic 2 table 2 := by unfold pilot; decide
theorem affine_excluded : ∀ a b : Fin 7, ¬ taught (affine a b) := by
  unfold taught pilot affine
  decide
theorem short_period_excluded (t : Nat → Nat) : ¬ taught (periodic 2 t) := by
  intro ht
  have h : t 0 = 3 := ht.1.1
  have k : t 0 = 5 := ht.2.1
  exact (by decide : 3 ≠ (5:Nat)) (h.symm.trans k)
theorem period_four_exists : taught (periodic 4 table) := by unfold taught pilot; decide
theorem period_four_heldout (t : Nat → Nat) (h : taught (periodic 4 t)) :
    periodic 4 t 4 = 3 ∧ periodic 4 t 9 = 1 ∧ periodic 4 t 18 = 5 ∧ periodic 4 t 27 = 6 :=
  ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩
end GSD8.PeriodicLesson
