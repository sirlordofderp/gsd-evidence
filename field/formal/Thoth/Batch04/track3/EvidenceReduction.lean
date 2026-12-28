import Lean
namespace CSC.Genesis119
universe u
/-- Positive-length reachability; no empty path is counted. -/
inductive Reaches {X : Type u} (E : X → X → Prop) : X → X → Prop
  | one {x y} : E x y → Reaches E x y
  | snoc {x y z} : Reaches E x y → E y z → Reaches E x z

theorem append {X : Type u} {E : X → X → Prop} {x y z : X}
    (p : Reaches E x y) (q : Reaches E y z) : Reaches E x z := by
  induction q with
  | one e => exact .snoc p e
  | snoc _ e ih => exact .snoc ih e

theorem expand_edges {X : Type u} {E H : X → X → Prop}
    (edge : ∀ a b, E a b → Reaches H a b) {x y} (p : Reaches E x y) :
    Reaches H x y := by
  induction p with
  | one h => exact edge _ _ h
  | snoc _ e ih => exact append ih (edge _ _ e)

def join {X : Type u} (E H : X → X → Prop) := fun a b => E a b ∨ H a b

theorem lift_edges {X : Type u} {E H : X → X → Prop}
    (r : ∀ a b, E a b → Reaches H a b) (Y : X → X → Prop) :
    ∀ a b, join E Y a b → Reaches (join H Y) a b := by
  intro a b h
  rcases h with e | y
  · exact expand_edges (fun _ _ q => .one (Or.inl q)) (r a b e)
  · exact .one (Or.inr y)

theorem insertion_stable {X : Type u} {E H : X → X → Prop}
    (h : ∀ x y, Reaches E x y ↔ Reaches H x y) (Y : X → X → Prop) (a b : X) :
    Reaches (join E Y) a b ↔ Reaches (join H Y) a b :=
  ⟨expand_edges (lift_edges (fun x y q => (h x y).1 (.one q)) Y),
   expand_edges (lift_edges (fun x y q => (h x y).2 (.one q)) Y)⟩

inductive V | a | b | c deriving DecidableEq
open V
def line (x y : V) := (x = a ∧ y = b) ∨ (x = b ∧ y = c)
def extra (x y : V) := line x y ∨ (x = a ∧ y = c)
def retireBC (E : V → V → Prop) := fun x y => E x y ∧ ¬ (x = b ∧ y = c)

theorem same_prior (x y : V) : Reaches line x y ↔ Reaches extra x y := by
  constructor
  · exact expand_edges (fun _ _ e => .one (Or.inl e))
  · apply expand_edges; intro i j h
    rcases h with hl | ⟨rfl,rfl⟩
    · exact .one hl
    · exact .snoc (.one (Or.inl ⟨rfl,rfl⟩)) (Or.inr ⟨rfl,rfl⟩)

theorem ends_in_b {x y : V} (p : Reaches (retireBC line) x y) : y = b := by
  have terminal : ∀ i j, retireBC line i j → j = b := by
    intro i j h
    rcases h with ⟨hl,hcut⟩
    rcases hl with ⟨_,hj⟩ | hbad
    · exact hj
    · exact False.elim (hcut hbad)
  cases p with
  | one h => exact terminal _ _ h
  | snoc _ h => exact terminal _ _ h

theorem different_after_retirement :
    Reaches (retireBC extra) a c ∧ ¬ Reaches (retireBC line) a c := by
  constructor
  · exact .one ⟨Or.inr ⟨rfl,rfl⟩,fun h => V.noConfusion h.1⟩
  · intro h; exact V.noConfusion (ends_in_b h)

theorem no_closure_only_revision :
    ¬ ∃ d : (V → V → Prop) → Prop, ∀ E, d (Reaches E) ↔ Reaches (retireBC E) a c := by
  rintro ⟨d,hd⟩
  have same : Reaches line = Reaches extra := funext (fun x => funext (fun y => propext (same_prior x y)))
  have pos := (hd extra).2 different_after_retirement.1
  rw [← same] at pos
  exact different_after_retirement.2 ((hd line).1 pos)

end CSC.Genesis119
#print axioms CSC.Genesis119.append
#print axioms CSC.Genesis119.expand_edges
#print axioms CSC.Genesis119.lift_edges
#print axioms CSC.Genesis119.insertion_stable
#print axioms CSC.Genesis119.same_prior
#print axioms CSC.Genesis119.ends_in_b
#print axioms CSC.Genesis119.different_after_retirement
#print axioms CSC.Genesis119.no_closure_only_revision
