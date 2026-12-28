import Mathlib.Data.Fintype.Prod

namespace GSD17.ThreeBitBayesCode

abbrev W := Bool × Bool × Bool
def shift (v : W) (b : Bool) : W := (v.2.1,v.2.2,b)
def lead (w : W) : Option Bool :=
  if w.1 = w.2.1 ∧ w.2.1 ≠ w.2.2 then none else some w.1

theorem three_colors_suffice : ∀ (v : W) (b : Bool),
    lead (shift v b) = lead v ↔ shift v b = v := by decide

-- Periodic 001,010,100 windows form a triangle. A label comparison
-- separating all non-loop shifts therefore cannot be Boolean-valued.
theorem no_two_colors (e : W → Bool)
    (ok : ∀ v b, shift v b ≠ v → e (shift v b) ≠ e v) : False := by
  have x := ok (false,false,true) false (by decide)
  have y := ok (false,true,false) false (by decide)
  have z := ok (true,false,false) true (by decide)
  change e (false,true,false) ≠ e (false,false,true) at x
  change e (true,false,false) ≠ e (false,true,false) at y
  change e (false,false,true) ≠ e (true,false,false) at z
  cases a : e (false,true,false) <;> cases b : e (true,false,false) <;>
    cases c : e (false,false,true) <;> simp_all

end GSD17.ThreeBitBayesCode
