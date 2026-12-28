import Mathlib.Data.Set.Function

/- T010: complete forward equality records. Named operations, marked start ports,
total action and equality comparisons are given. Only the generated part occurs. -/
namespace GSD6.ForwardEquality
variable {A I X Y : Type}

def eval (step : A → X → X) (gen : I → X) (i : I) : List A → X
  | [] => gen i
  | a::w => step a (eval step gen i w)

def val (s : A → X → X) (x : I → X) (t : I × List A) : X := eval s x t.1 t.2
abbrev Reach (s : A → X → X) (x : I → X) := Set.range (val s x)
def atTerm (s : A → X → X) (x : I → X) (t : I × List A) : Reach s x :=
  ⟨val s x t, t, rfl⟩
def act (s : A → X → X) (x : I → X) (a : A) (r : Reach s x) : Reach s x :=
  ⟨s a r.1, by rcases r.2 with ⟨⟨i,w⟩,e⟩; exact ⟨(i,a::w),congrArg (s a) e⟩⟩

def Agrees (s : A → X → X) (x : I → X) (q : A → Y → Y) (y : I → Y) : Prop :=
  ∀ t u, val s x t = val s x u ↔ val q y t = val q y u

def Matches (s : A → X → X) (x : I → X) (q : A → Y → Y) (y : I → Y)
    (e : Reach s x ≃ Reach q y) : Prop :=
  (∀ i, e (atTerm s x (i,[])) = atTerm q y (i,[])) ∧
  (∀ a r, e (act s x a r) = act q y a (e r))

private theorem forced (s : A → X → X) (x : I → X) (q : A → Y → Y) (y : I → Y)
    (e : Reach s x ≃ Reach q y) (h : Matches s x q y e) (i : I) (w : List A) :
    e (atTerm s x (i,w)) = atTerm q y (i,w) := by
  induction w with
  | nil => exact h.1 i
  | cons a w ih => change e (act s x a (atTerm s x (i,w))) = act q y a (atTerm q y (i,w)); rw [h.2, ih]

private noncomputable def transfer (s : A → X → X) (x : I → X) (q : A → Y → Y) (y : I → Y)
    (r : Reach s x) : Reach q y := atTerm q y (Classical.choose r.2)

private theorem transfer_term (s : A → X → X) (x : I → X) (q : A → Y → Y) (y : I → Y)
    (h : Agrees s x q y) (t : I × List A) :
    transfer s x q y (atTerm s x t) = atTerm q y t :=
  Subtype.ext ((h _ _).mp (Classical.choose_spec (atTerm s x t).2))

theorem record_iff_unique_generated_iso (s : A → X → X) (x : I → X)
    (q : A → Y → Y) (y : I → Y) :
    Agrees s x q y ↔ ∃! e : Reach s x ≃ Reach q y, Matches s x q y e := by
  constructor
  · intro h
    have hr : Agrees q y s x := fun t u => (h t u).symm
    let e : Reach s x ≃ Reach q y := {
      toFun := transfer s x q y
      invFun := transfer q y s x
      left_inv := by
        rintro ⟨_,t,rfl⟩
        change transfer q y s x (transfer s x q y (atTerm s x t)) = atTerm s x t
        rw [transfer_term _ _ _ _ h, transfer_term _ _ _ _ hr]
      right_inv := by
        rintro ⟨_,t,rfl⟩
        change transfer s x q y (transfer q y s x (atTerm q y t)) = atTerm q y t
        rw [transfer_term _ _ _ _ hr, transfer_term _ _ _ _ h] }
    have et (t : I × List A) : e (atTerm s x t) = atTerm q y t := transfer_term _ _ _ _ h t
    refine ⟨e,⟨fun i => et _,?_⟩,?_⟩
    · rintro a ⟨_,⟨i,w⟩,rfl⟩
      change e (atTerm s x (i,a::w)) = act q y a (e (atTerm s x (i,w)))
      rw [et, et]; rfl
    · intro f hf
      apply Equiv.ext
      rintro ⟨_,⟨i,w⟩,rfl⟩
      exact (forced _ _ _ _ f hf i w).trans (et _).symm
  · rintro ⟨e,he,_⟩ ⟨i,w⟩ ⟨j,v⟩
    constructor
    · intro eqv
      have eq' : atTerm s x (i,w) = atTerm s x (j,v) := Subtype.ext eqv
      have hh := congrArg (fun r => e r) eq'
      simp only [forced _ _ _ _ e he] at hh
      exact congrArg Subtype.val hh
    · intro eqv
      have eq' : atTerm q y (i,w) = atTerm q y (j,v) := Subtype.ext eqv
      rw [← forced _ _ _ _ e he i w, ← forced _ _ _ _ e he j v] at eq'
      exact congrArg Subtype.val (e.injective eq')
#print axioms record_iff_unique_generated_iso
end GSD6.ForwardEquality
