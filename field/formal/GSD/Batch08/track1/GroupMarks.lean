import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

namespace GSD8.GroupMarks
abbrev K := Bool × Bool
abbrev X := K ⊕ Bool
abbrev Y := Fin 3 × Bool

def addK (u v : K) : K := (xor u.1 v.1,xor u.2 v.2)
def actX (g : K) : X → X
  | .inl x => .inl (addK g x)
  | .inr b => .inr b
def actY (g : K) (y : Y) : Y :=
  (y.1,xor (if y.1 = 0 then g.1 else if y.1 = 1 then g.2 else xor g.1 g.2) y.2)

theorem action_laws :
    (∀ x, actX (false,false) x = x) ∧ (∀ y, actY (false,false) y = y) ∧
    (∀ g h x, actX (addK g h) x = actX g (actX h x)) ∧
    (∀ g h y, actY (addK g h) y = actY g (actY h y)) := by decide

def marksX (g : K) := (Finset.univ.filter (fun x => actX g x = x)).card
def marksY (g : K) := (Finset.univ.filter (fun x => actY g x = x)).card

theorem character_values :
    (∀ g, marksX g = if g = (false,false) then 6 else 2) ∧
    (∀ g, marksY g = if g = (false,false) then 6 else 2) := by decide

theorem no_global_fixed_right : ¬ ∃ y, ∀ g, actY g y = y := by decide

theorem no_equivariant_map : ¬ ∃ f : X → Y, ∀ g x, f (actX g x) = actY g (f x) := by
  rintro ⟨f,hf⟩
  apply no_global_fixed_right
  exact ⟨f (.inr false),fun g => (hf g (.inr false)).symm⟩

end GSD8.GroupMarks
