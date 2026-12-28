import Lean
namespace CSC.Genesis107
universe u
/-- Membership in a family specifies feasible whole deterministic actions. -/
abbrev Family (X : Type u) := (X → X) → Prop
def edge {X : Type u} (F : Family X) (x y : X) := ∃ f, F f ∧ f x = y

theorem repeated_iff_joint {X : Type u} (F : Family X) (x y : X) :
    (∃ f, F f ∧ f (f x) = y) ↔ ∃ z f, F f ∧ f x = z ∧ f z = y := by
  constructor
  · rintro ⟨f,hf,hh⟩; exact ⟨f x,f,hf,rfl,hh⟩
  · rintro ⟨z,f,hf,hz,hh⟩; exact ⟨f,hf,hz ▸ hh⟩

def twoPerm : Family Bool := fun f => f = id ∨ f = Bool.not

theorem both_edges : edge twoPerm false false ∧ edge twoPerm false true :=
  ⟨⟨id,Or.inl rfl,rfl⟩,⟨Bool.not,Or.inr rfl,rfl⟩⟩

theorem joint_square_cannot_flip :
    ¬ ∃ f, twoPerm f ∧ f (f false) = true := by
  rintro ⟨f, h, hh⟩
  rcases h with rfl | rfl <;> contradiction

theorem separate_can_joint_cannot :
    (∃ z, edge twoPerm false z ∧ edge twoPerm z true) ∧
    ¬ (∃ f, twoPerm f ∧ f (f false) = true) :=
  ⟨⟨false,both_edges.1,both_edges.2⟩,joint_square_cannot_flip⟩

end CSC.Genesis107
namespace CSC.Genesis108
open CSC.Genesis107
universe u
def steps {X : Type u} (x : X) : List (X → X) → X
  | [] => x
  | f :: rest => steps (f x) rest

/-- A Cartesian product of whole-action families. No cross-stage constraints. -/
inductive Admitted {X : Type u} : List (Family X) → List (X → X) → Prop
  | nil : Admitted [] []
  | cons {F Fs f fs} (head : F f) (tail : Admitted Fs fs) : Admitted (F::Fs) (f::fs)

def path {X : Type u} : List (Family X) → X → X → Prop
  | [], x, y => x = y
  | F :: Fs, x, y => ∃ z, edge F x z ∧ path Fs z y

theorem independent_path_exact {X : Type u} (Fs : List (Family X)) (x y : X) :
    path Fs x y ↔ ∃ fs, Admitted Fs fs ∧ steps x fs = y := by
  induction Fs generalizing x with
  | nil =>
    constructor
    · intro h; exact ⟨[], .nil, h⟩
    · rintro ⟨fs,hh,hy⟩; cases hh; exact hy
  | cons F Fs ih =>
    constructor
    · rintro ⟨z,⟨f,hf,rfl⟩,hz⟩
      obtain ⟨fs,hfs,hend⟩ := (ih (f x)).1 hz
      exact ⟨f::fs,.cons hf hfs,hend⟩
    · rintro ⟨fs,hs,hy⟩
      cases hs with
      | @cons _ _ f fs hf hfs =>
        exact ⟨f x,⟨f,hf,rfl⟩,(ih (f x)).2 ⟨fs,hfs,hy⟩⟩

end CSC.Genesis108
#print axioms CSC.Genesis107.repeated_iff_joint
#print axioms CSC.Genesis107.both_edges
#print axioms CSC.Genesis107.joint_square_cannot_flip
#print axioms CSC.Genesis107.separate_can_joint_cannot
#print axioms CSC.Genesis108.independent_path_exact
