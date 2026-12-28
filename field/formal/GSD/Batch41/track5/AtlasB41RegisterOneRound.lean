import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

/-! MS-007: the classical reversible upper bound at one step, for an
arbitrary finite named command menu and full visible readout. Early stopping
is depth zero, not an extra operation on the register. -/
namespace GSD41.RegisterOneRound
open scoped BigOperators
open Finset

structure Register {X A : Type} (f : A → X → X) (L : Type) where
  encode : X → L
  read : L → X
  step : A → Equiv.Perm L
  now : ∀ x, read (encode x) = x
  later : ∀ a x, read (step a (encode x)) = f a x

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A]

def fiber (f : A → X → X) (a : A) (y : X) := {x : X // f a x = y}

instance (f : A → X → X) (a : A) (y : X) : Fintype (fiber f a y) :=
  inferInstanceAs (Fintype {x : X // f a x = y})

def slots (f : A → X → X) (y : X) : ℕ :=
  max 1 (univ.sup (fun a => Fintype.card (fiber f a y)))

def labels (f : A → X → X) := Σ y : X, Fin (slots f y)

instance (f : A → X → X) : Fintype (labels f) :=
  inferInstanceAs (Fintype (Σ y : X, Fin (slots f y)))

private theorem fiber_le (f : A → X → X) (a : A) (y : X) :
    Fintype.card (fiber f a y) ≤ slots f y :=
  (Finset.le_sup (s := univ) (f := fun b => Fintype.card (fiber f b y)) (mem_univ a)).trans
    (le_max_right _ _)

noncomputable def initial (f : A → X → X) : X ↪ labels f where
  toFun y := ⟨y,⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  inj' := fun _ _ h => congrArg Sigma.fst h

noncomputable def fiberPack (f : A → X → X) (a : A) :
    (Σ y : X, fiber f a y) ↪ labels f where
  toFun p := ⟨p.1, Fin.castLE (fiber_le f a p.1) (Fintype.equivFin _ p.2)⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hs : i = j := congrArg Sigma.fst h
    subst j
    apply congrArg (Sigma.mk i)
    apply (Fintype.equivFin (fiber f a i)).injective
    apply Fin.ext
    exact congrArg (fun p : labels f => p.2.val) h

noncomputable def target (f : A → X → X) (a : A) : X ↪ labels f where
  toFun x := fiberPack f a ⟨f a x,⟨x,rfl⟩⟩
  inj' := by
    intro x y h
    exact congrArg (fun p : Σ y, fiber f a y => p.2.val) ((fiberPack f a).injective h)

noncomputable def complete {D L : Type} [Fintype D] [Finite L] (i j : D ↪ L) : Equiv.Perm L := by
  classical
  exact (i.toEquivRange.symm.trans j.toEquivRange).extendSubtype

theorem complete_respects_assignment {D L : Type} [Fintype D] [Finite L] (i j : D ↪ L) (x : D) :
    complete i j (i x) = j x := by
  classical
  unfold complete
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨x,rfl⟩]
  change j (i.toEquivRange.symm _) = _
  exact congrArg j (i.toEquivRange.symm_apply_apply x)

noncomputable def attaining_register (f : A → X → X) : Register f (labels f) where
  encode := initial f
  read := Sigma.fst
  step a := complete (initial f) (target f a)
  now _ := rfl
  later a x := by
    rw [complete_respects_assignment]
    rfl

theorem attained_capacity (f : A → X → X) :
    Nonempty (Register f (labels f)) ∧ Fintype.card (labels f) = ∑ y, slots f y := by
  exact ⟨⟨attaining_register f⟩, by simp [labels, Fintype.card_sigma]⟩

theorem per_color_necessity {L : Type} [Fintype L] (f : A → X → X)
    (m : Register f L) (y : X) :
    slots f y ≤ Fintype.card {l : L // m.read l = y} := by
  have h0 : 1 ≤ Fintype.card {l : L // m.read l = y} :=
    Fintype.card_pos_iff.mpr ⟨⟨m.encode y, m.now y⟩⟩
  have hc (a : A) : Fintype.card (fiber f a y) ≤ Fintype.card {l : L // m.read l = y} := by
    let go (b : fiber f a y) : {l : L // m.read l = y} :=
      ⟨m.step a (m.encode b.val), (m.later a b.val).trans b.property⟩
    apply Fintype.card_le_of_injective go
    intro b c e
    apply Subtype.ext
    have he := (m.step a).injective (congrArg Subtype.val e)
    exact (m.now b.val).symm.trans ((congrArg m.read he).trans (m.now c.val))
  unfold slots
  exact max_le h0 (Finset.sup_le_iff.mpr fun a _ => hc a)

theorem capacity_lower {L : Type} [Fintype L] (f : A → X → X) (m : Register f L) :
    (∑ y, slots f y) ≤ Fintype.card L := by
  have h := Finset.sum_le_sum (s := (univ : Finset X))
    (fun y _ => per_color_necessity f m y)
  exact h.trans_eq (by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv m.read))

/-- An actual finite classical register achieves the recurrence at H=1. -/
theorem one_round_minimum (f : A → X → X) :
    IsLeast {n : ℕ | ∃ L : Type, ∃ FT : Fintype L, @Fintype.card L FT = n ∧
      Nonempty (Register f L)} (∑ y, slots f y) := by
  constructor
  · exact ⟨labels f, inferInstance, (attained_capacity f).2, (attained_capacity f).1⟩
  · rintro n ⟨L,FT,hn,⟨m⟩⟩
    letI := FT
    exact (capacity_lower f m).trans_eq hn

end GSD41.RegisterOneRound
