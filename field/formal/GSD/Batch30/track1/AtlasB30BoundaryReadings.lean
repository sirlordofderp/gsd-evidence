import MarkedWords
import Mathlib.Logic.Equiv.Basic

/-! CEX-001. All concrete transformations on one fixed nonempty type, with
    ordinary composition f ∘ g (g first). A transformation monoid is a special
    case of the family M below; the proof needs only that all constants belong. -/
namespace GSD30.BoundaryReadings

variable {X : Type}

def IsLeftZero (M : (X → X) → Prop) (z : X → X) :=
  ∀ g, M g → z ∘ g = z

theorem left_zero_iff_constant (M : (X → X) → Prop) (allConst : ∀ x : X, M (fun _ => x))
    (x₀ : X) (z : X → X) :
    IsLeftZero M z ↔ ∃ x : X, z = fun _ => x := by
  constructor
  · intro hz
    exact ⟨z x₀, funext fun x => (congrFun (hz (fun _ => x₀) (allConst x₀)) x).symm⟩
  · rintro ⟨x,rfl⟩ g _
    rfl

/-- The algebraic left zeros in the faithful transformation family are indexed
    by exactly the points, without needing the symbols for tests. -/
theorem left_zeros_recover_points (M : (X → X) → Prop) (allConst : ∀ x : X, M (fun _ => x))
    (x₀ : X) :
    Nonempty ({z : X → X // M z ∧ IsLeftZero M z} ≃ X) := by
  refine ⟨{toFun := fun z => z.val x₀,
           invFun := fun x => ⟨fun _ => x, allConst x, fun _ _ => rfl⟩,
           left_inv := ?_, right_inv := fun _ => rfl}⟩
  intro z
  apply Subtype.ext
  exact funext (fun x => congrFun (z.property.2 (fun _ => x₀) (allConst x₀)) x)

/-- The archived two-point identity test example survives changing the action
    to the *full* transformation power on those points: all constants are now
    available, but composition still has not specified the named readout. -/
theorem readout_free_even_with_constants :
    ((∀ x y : Bool, (GSD28.MarkedWords.agree (fun (_ : Unit) b => b) (Y := fun _ : Unit => Bool)
       (fun _ _ => false)).r x y) ∧
     (∀ x y : Bool, (GSD28.MarkedWords.agree (fun (_ : Unit) b => b) (Y := fun _ : Unit => Bool)
       (fun _ b => b)).r x y ↔ x = y)) ∧
    ((∀ x y : Bool, (GSD28.MarkedWords.agree (fun (a : Bool → Bool) b => a b) (Y := fun _ : Unit => Bool)
       (fun _ _ => false)).r x y) ∧
     (∀ x y : Bool, (GSD28.MarkedWords.agree (fun (a : Bool → Bool) b => a b) (Y := fun _ : Unit => Bool)
       (fun _ b => b)).r x y ↔ x = y)) := by
  refine ⟨GSD28.MarkedWords.marks_change_classes, fun _ _ => rfl, ?_⟩
  intro x y
  exact ⟨fun h => congrFun (congrFun h []) (), fun h => h ▸ rfl⟩

end GSD30.BoundaryReadings
