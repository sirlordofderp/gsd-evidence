-- CSC-001 C021 Division 4: feasible pairs, projections, and marginal-information loss.
namespace Thoth.C021
variable {A B : Type} (H : A → B → Prop)
def left (a : A) := ∃ b, H a b
def right (b : B) := ∃ a, H a b
def hull (a : A) (b : B) := left H a ∧ right H b
def crossed := ∀ a b c d, H a b → H c d → H a d
theorem hull_exact_iff : (∀ a b, hull H a b ↔ H a b) ↔ crossed H := by
  constructor
  · intro e a b c d hab hcd
    exact (e a d).mp ⟨⟨b,hab⟩,⟨c,hcd⟩⟩
  · intro h a b
    constructor
    · rintro ⟨⟨d,had⟩,⟨c,hcb⟩⟩
      exact h a d c b had hcb
    · intro hab
      exact ⟨⟨b,hab⟩,⟨a,hab⟩⟩
def forced (g : A → B → Prop) :=
  (∃ a b, H a b) ∧ ∀ a b, H a b → g a b
theorem hull_forcing_conservative (g : A → B → Prop) (h : forced (hull H) g) :
    forced H g := by
  obtain ⟨⟨a, _, ⟨⟨b, hab⟩,_⟩⟩, e⟩ := h
  exact ⟨⟨a,b,hab⟩,fun x y xy => e x y ⟨⟨y,xy⟩,⟨x,xy⟩⟩⟩
abbrev same (x y : Bool) := x = y
abbrev diff (x y : Bool) := x ≠ y
theorem identical_projections :
    left same = left diff ∧ right same = right diff := by
  constructor <;> funext x <;> apply propext <;> cases x <;> constructor <;>
    intro _ <;> first | exact ⟨true, by decide⟩ | exact ⟨false, by decide⟩
theorem opposite_forced :
    forced same same ∧ forced diff (fun x y => ¬same x y) :=
  ⟨⟨⟨false,false,rfl⟩,fun _ _ h => h⟩,
   ⟨⟨false,true,by decide⟩,fun _ _ h => h⟩⟩
theorem no_correct_marginal_decider (f : (Bool → Prop) → (Bool → Prop) → Bool) :
    ¬ (f (left same) (right same) = true ∧ f (left diff) (right diff) = false) := by
  intro ⟨hs,hd⟩
  rw [identical_projections.1, identical_projections.2, hd] at hs
  contradiction
end Thoth.C021
