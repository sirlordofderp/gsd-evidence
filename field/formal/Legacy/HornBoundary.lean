import Lean

namespace UCFH.Wave24

universe u
abbrev Pred (α : Type u) := α → Prop

def Included {α : Type u} (S T : Pred α) : Prop :=
  ∀ x, S x → T x

def union {α : Type u} (S T : Pred α) : Pred α :=
  fun x => S x ∨ T x

def inter {α : Type u} (S T : Pred α) : Pred α :=
  fun x => S x ∧ T x

structure Rule (α : Type u) where
  body : Pred α
  head : α

def RuleClosed {α : Type u} (R : Rule α → Prop) (S : Pred α) : Prop :=
  ∀ r, R r → Included r.body S → S r.head

def close {α : Type u} (R : Rule α → Prop) (X : Pred α) : Pred α :=
  fun x => ∀ S : Pred α, Included X S → RuleClosed R S → S x

theorem closeExtensive {α : Type u} (R : Rule α → Prop)
    (X : Pred α) : Included X (close R X) := by
  intro x hx S hXS _
  exact hXS x hx

theorem closeLeast {α : Type u} (R : Rule α → Prop)
    (X S : Pred α) (hXS : Included X S) (hS : RuleClosed R S) :
    Included (close R X) S := by
  intro x hx
  exact hx S hXS hS

theorem closeClosed {α : Type u} (R : Rule α → Prop)
    (X : Pred α) : RuleClosed R (close R X) := by
  intro r hr hbody S hXS hS
  apply hS r hr
  intro x hx
  exact hbody x hx S hXS hS

theorem closeMonotone {α : Type u} (R : Rule α → Prop)
    (X Y : Pred α) (hXY : Included X Y) :
    Included (close R X) (close R Y) := by
  apply closeLeast R X (close R Y)
  · intro x hx
    exact closeExtensive R Y x (hXY x hx)
  · exact closeClosed R Y

theorem closeIdempotentPointwise {α : Type u} (R : Rule α → Prop)
    (X : Pred α) (x : α) : close R (close R X) x ↔ close R X x := by
  constructor
  · exact closeLeast R (close R X) (close R X) (fun _ h => h) (closeClosed R X) x
  · exact closeExtensive R (close R X) x

def Unary {α : Type u} (r : Rule α) : Prop :=
  ∃ p, ∀ x, r.body x ↔ x = p

def BoundaryLaw {α : Type u} (R : Rule α → Prop) (B : Pred α) : Prop :=
  ∀ r, R r → Unary r ∨ Included r.body B

def additionPart {α : Type u} (R : Rule α → Prop)
    (B C U : Pred α) : Pred α :=
  close R (union U (inter C B))

theorem boundaryUnionClosed {α : Type u} (R : Rule α → Prop)
    (B C U : Pred α) (hb : BoundaryLaw R B) (hc : RuleClosed R C) :
    RuleClosed R (union C (additionPart R B C U)) := by
  let D := additionPart R B C U
  have hd : RuleClosed R D := closeClosed R (union U (inter C B))
  intro r hr hall
  change C r.head ∨ D r.head
  cases hb r hr with
  | inl hu =>
    obtain ⟨p, hp⟩ := hu
    have hx : C p ∨ D p := hall p ((hp p).mpr rfl)
    cases hx with
    | inl hcp =>
      apply Or.inl
      apply hc r hr
      intro x hxb
      have eqp : x = p := (hp x).mp hxb
      exact eqp.symm ▸ hcp
    | inr hdp =>
      apply Or.inr
      apply hd r hr
      intro x hxb
      have eqp : x = p := (hp x).mp hxb
      exact eqp.symm ▸ hdp
  | inr hsub =>
    apply Or.inr
    apply hd r hr
    intro x hxb
    cases hall x hxb with
    | inl hxC =>
      exact closeExtensive R (union U (inter C B)) x
        (Or.inr ⟨hxC, hsub x hxb⟩)
    | inr hxD => exact hxD

theorem boundaryIdentityPointwise {α : Type u} (R : Rule α → Prop)
    (B C U : Pred α) (hb : BoundaryLaw R B) (hc : RuleClosed R C)
    (x : α) :
    close R (union C U) x ↔ union C (additionPart R B C U) x := by
  constructor
  · intro hx
    have hsub : Included (union C U) (union C (additionPart R B C U)) := by
      intro y hy
      cases hy with
      | inl hyC => exact Or.inl hyC
      | inr hyU =>
        exact Or.inr (closeExtensive R (union U (inter C B)) y (Or.inl hyU))
    exact closeLeast R (union C U) (union C (additionPart R B C U))
      hsub (boundaryUnionClosed R B C U hb hc) x hx
  · intro hx
    cases hx with
    | inl hxC => exact closeExtensive R (union C U) x (Or.inl hxC)
    | inr hxD =>
      have h : Included (union U (inter C B)) (union C U) := by
        intro y hy
        cases hy with
        | inl hyU => exact Or.inr hyU
        | inr hyCB => exact Or.inl hyCB.1
      exact closeMonotone R (union U (inter C B)) (union C U) h x hxD

theorem boundaryIdentity {α : Type u} (R : Rule α → Prop)
    (B C U : Pred α) (hb : BoundaryLaw R B) (hc : RuleClosed R C) :
    close R (union C U) = union C (additionPart R B C U) := by
  funext x
  exact propext (boundaryIdentityPointwise R B C U hb hc x)

theorem boundaryRoutes {α : Type u} (R : Rule α → Prop)
    (B C U : Pred α) (hb : BoundaryLaw R B) (hc : RuleClosed R C)
    (x : α) (hxB : B x) :
    close R (union C U) x ↔ additionPart R B C U x := by
  constructor
  · intro hx
    cases (boundaryIdentityPointwise R B C U hb hc x).mp hx with
    | inl hxC =>
      exact closeExtensive R (union U (inter C B)) x (Or.inr ⟨hxC, hxB⟩)
    | inr hxD => exact hxD
  · intro hxD
    exact (boundaryIdentityPointwise R B C U hb hc x).mpr (Or.inr hxD)

theorem unchangedUnlessForced {α : Type u} (R : Rule α → Prop)
    (B C U : Pred α) (hb : BoundaryLaw R B) (hc : RuleClosed R C)
    (x : α) (hn : ¬ additionPart R B C U x) :
    close R (union C U) x ↔ C x := by
  constructor
  · intro hx
    cases (boundaryIdentityPointwise R B C U hb hc x).mp hx with
    | inl hxC => exact hxC
    | inr hxD => exact False.elim (hn hxD)
  · intro hxC
    exact (boundaryIdentityPointwise R B C U hb hc x).mpr (Or.inl hxC)

#print axioms closeExtensive
#print axioms closeLeast
#print axioms closeClosed
#print axioms closeMonotone
#print axioms closeIdempotentPointwise
#print axioms boundaryUnionClosed
#print axioms boundaryIdentityPointwise
#print axioms boundaryIdentity
#print axioms boundaryRoutes
#print axioms unchangedUnlessForced

end UCFH.Wave24
