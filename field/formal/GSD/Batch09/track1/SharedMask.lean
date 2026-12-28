import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace GSD9.SharedMask
abbrev Row := Bool × Bool
def readPair (x : Row) (z : Bool) : Row := (xor x.1 z,xor x.2 z)
def shared (x y : Row) := (Finset.univ.filter (fun z : Bool => readPair x z = y)).card
def fresh (x y : Row) := (Finset.univ.filter (fun z : Row => (xor x.1 z.1,xor x.2 z.2) = y)).card
theorem one_read : ∀ a b : Bool, (Finset.univ.filter (fun z : Bool => xor a z = b)).card = 1 := by decide
theorem shared_law : ∀ x y, shared x y = if xor x.1 x.2 = xor y.1 y.2 then 1 else 0 := by decide
theorem fresh_law : ∀ x y, fresh x y = 1 := by decide
theorem same_law_iff (x u : Row) :
   (∀ y, shared x y = shared u y) ↔ xor x.1 x.2 = xor u.1 u.2 := by
  rcases x with ⟨a,b⟩; rcases u with ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
end GSD9.SharedMask
