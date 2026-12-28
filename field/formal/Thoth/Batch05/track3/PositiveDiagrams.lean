import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finite.Basic

namespace GSD5.Gen103
variable {I C X Y V : Type} {ar : I → Nat}

structure World (I C : Type) (ar : I → Nat) (X : Type) where
  rel : (i : I) → (Fin (ar i) → X) → Prop
  named : C → X

structure Hom (A : World I C ar X) (B : World I C ar Y) where
  map : X → Y
  rel : ∀ i t, A.rel i t → B.rel i (map ∘ t)
  named : ∀ c, map (A.named c) = B.named c

/-- Finitary existential-positive language. Finite conjunctions and finite tuple
    binders abbreviate iterated ordinary conjunctions and existential binders.
    A constant occurrence can be expressed by a variable equated to that name. -/
inductive Pos (I C : Type) (ar : I → Nat) : Type → Type 1
  | rel {V} (i : I) (t : Fin (ar i) → V) : Pos I C ar V
  | eqv {V} (v w : V) : Pos I C ar V
  | named {V} (v : V) (c : C) : Pos I C ar V
  | both {V} (l r : Pos I C ar V) : Pos I C ar V
  | either {V} (l r : Pos I C ar V) : Pos I C ar V
  | allOf {V : Type} (J : Type) (hJ : Finite J) (f : J → Pos I C ar V) : Pos I C ar V
  | exBlock {V : Type} (J : Type) (hJ : Finite J) (f : Pos I C ar (J ⊕ V)) : Pos I C ar V

def Holds (A : World I C ar X) : {V : Type} → Pos I C ar V → (V → X) → Prop
  | _, .rel i t, a => A.rel i (a ∘ t)
  | _, .eqv u v, a => a u = a v
  | _, .named v c, a => a v = A.named c
  | _, .both l r, a => Holds A l a ∧ Holds A r a
  | _, .either l r, a => Holds A l a ∨ Holds A r a
  | _, .allOf _ _ f, a => ∀ j, Holds A (f j) a
  | _, .exBlock J _ f, a => ∃ t : J → _, Holds A f (Sum.elim t a)

theorem hom_preserves {A : World I C ar X} {B : World I C ar Y} (h : Hom A B) (p : Pos I C ar V)
    (a : V → X) : Holds A p a → Holds B p (h.map ∘ a) := by
  induction p with
  | rel i t => exact h.rel i (a ∘ t)
  | eqv => exact congrArg h.map
  | named v c => exact fun eq => (congrArg h.map eq).trans (h.named c)
  | both _ _ hl hr => exact fun ⟨l,r⟩ => ⟨hl a l, hr a r⟩
  | either _ _ hl hr => exact Or.imp (hl a) (hr a)
  | allOf _ _ _ ih => exact fun hold j => ih j a (hold j)
  | exBlock _ _ f ih =>
    rintro ⟨w,hw⟩
    refine ⟨h.map ∘ w, ?_⟩
    have e := ih (Sum.elim w a) hw
    convert e using 1
    funext t; cases t <;> rfl

abbrev Sent (A : World I C ar X) (p : Pos I C ar Empty) := Holds A p Empty.elim

theorem sentence_preserved {A : World I C ar X} {B : World I C ar Y} (h : Hom A B)
    (p : Pos I C ar Empty) : Sent A p → Sent B p := by
  intro e
  have hh := hom_preserves h p Empty.elim e
  have he : h.map ∘ (Empty.elim : Empty → X) = Empty.elim := by funext x; cases x
  rw [he] at hh
  exact hh

/-- The diagram lists *true* atoms only, plus one equality per licensed name;
    there is no private complete diagram or hidden negative information. -/
def Diagram [Finite I] [Finite C] [Finite X] (A : World I C ar X) : Pos I C ar Empty :=
  .exBlock X inferInstance (.both
    (.allOf ((i : I) × {t : Fin (ar i) → X // A.rel i t}) inferInstance
       (fun ⟨i,t⟩ => .rel i (Sum.inl ∘ t.val)))
    (.allOf C inferInstance (fun c => .named (.inl (A.named c)) c)))

theorem diagram_iff [Finite I] [Finite C] [Finite X]
    (A : World I C ar X) (B : World I C ar Y) :
    Sent B (Diagram A) ↔ Nonempty (Hom A B) := by
  constructor
  · rintro ⟨w,hr,hc⟩
    exact ⟨⟨w,fun i t ht => hr ⟨i,t,ht⟩,hc⟩⟩
  · rintro ⟨h⟩
    exact ⟨h.map,fun ⟨i,t,ht⟩ => h.rel i t ht,h.named⟩

theorem all_sentences_iff_mutual [Finite I] [Finite C] [Finite X] [Finite Y]
    (A : World I C ar X) (B : World I C ar Y) :
    (∀ p : Pos I C ar Empty, Sent A p ↔ Sent B p) ↔
      Nonempty (Hom A B) ∧ Nonempty (Hom B A) := by
  constructor
  · intro eq
    have ident (Z : Type) (W : World I C ar Z) : Hom W W :=
      ⟨id,fun _ _ hw => hw,fun _ => rfl⟩
    exact ⟨(diagram_iff A B).mp ((eq _).mp ((diagram_iff A A).mpr ⟨ident _ _⟩)),
           (diagram_iff B A).mp ((eq _).mpr ((diagram_iff B B).mpr ⟨ident _ _⟩))⟩
  · rintro ⟨⟨h⟩,⟨g⟩⟩ p
    exact ⟨sentence_preserved h p,sentence_preserved g p⟩

end GSD5.Gen103

#print axioms GSD5.Gen103.hom_preserves
#print axioms GSD5.Gen103.sentence_preserved
#print axioms GSD5.Gen103.diagram_iff
#print axioms GSD5.Gen103.all_sentences_iff_mutual
