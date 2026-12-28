import Mathlib.Tactic
namespace GSD.B06.Patch

/-- An execution either arrives at an endpoint or explicitly fails at a stage. -/
inductive Outcome (B C : Type*) where
  | firstDead
  | secondDead (y : B)
  | finish (y : B) (z : C)

def trace {A B C : Type*} (E : A → B → Prop) (F : B → C → Prop) (x : A) : Outcome B C → Prop
  | .firstDead => ¬∃ y, E x y
  | .secondDead y => E x y ∧ ¬∃ z, F y z
  | .finish y z => E x y ∧ F y z

def accepts {A B C : Type*} (P : A → C → Prop) (x : A) : Outcome B C → Prop
  | .firstDead | .secondDead _ => False
  | .finish _ z => P x z

/-- All reachable executions succeed, precisely when the local nonblocking
guard and the source-indexed terminal guard both hold. -/
theorem exact_guard {A B C : Type*} (E : A → B → Prop) (F : B → C → Prop)
    (S : Set A) (P : A → C → Prop) :
    (∀ x ∈ S, ∀ o, trace E F x o → accepts P x o) ↔
    ∀ x ∈ S, (∃ y,E x y) ∧ ∀ y,E x y → (∃ z,F y z) ∧ ∀ z,F y z → P x z := by
  classical
  constructor
  · intro h x hx
    refine ⟨by by_contra hn; exact h x hx .firstDead hn, ?_⟩
    intro y hy
    refine ⟨by by_contra hn; exact h x hx (.secondDead y) ⟨hy,hn⟩,?_⟩
    exact fun z hz => h x hx (.finish y z) ⟨hy,hz⟩
  · intro h x hx o hr
    obtain ⟨live,k⟩ := h x hx
    cases o with
    | firstDead => exact (hr live).elim
    | secondDead y => exact (hr.2 (k y hr.1).1).elim
    | finish y z => exact (k y hr.1).2 z hr.2

/-- Across all refinements certified on D but unspecified outside D,
guaranteed access to a second step is equivalent to first-stage range in D. -/
theorem weakest_domain {A B : Type*} (S : Set A) (D : Set B) (E : A → B → Prop) :
    (∀ F : B → Unit → Prop, (∀ y ∈ D, ∃ z,F y z) →
      ∀ x ∈ S, ∀ y,E x y → ∃ z,F y z) ↔ ∀ x ∈ S, ∀ y,E x y → y ∈ D := by
  constructor
  · intro h x hx y hy
    exact (h (fun b _ => b ∈ D) (fun _ hD => ⟨(),hD⟩) x hx y hy).choose_spec
  · exact fun h F hD x hx y hy => hD y (h x hx y hy)

theorem existence_not_total :
    let E : Unit → Bool → Prop := fun _ _ => True
    let F : Bool → Unit → Prop := fun b _ => b = true
    let P : Unit → Unit → Prop := fun _ _ => True
    (∃ y z, E () y ∧ F y z ∧ P () z) ∧
    ¬ (∀ o, trace E F () o → accepts P () o) := by
  refine ⟨⟨true,(),trivial,rfl,trivial⟩,?_⟩
  intro h
  apply h (.secondDead false)
  exact ⟨trivial,by rintro ⟨_,h⟩; contradiction⟩

#print axioms exact_guard
#print axioms weakest_domain
#print axioms existence_not_total
end GSD.B06.Patch
