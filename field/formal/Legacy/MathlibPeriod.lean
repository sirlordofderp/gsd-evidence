import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.ZMod.Basic

namespace UCFH.PeriodMathlib

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def delta (f : G → H) (v x : G) : H :=
  f (x + v) - f x

theorem delta_cocycle (f : G → H) (v w x : G) :
    delta f (v + w) x = delta f v x + delta f w (x + v) := by
  change f (x + (v + w)) - f x =
    (f (x + v) - f x) + (f ((x + v) + w) - f (x + v))
  rw [← add_assoc x v w,
    add_comm (f (x + v) - f x) (f ((x + v) + w) - f (x + v)),
    sub_add_sub_cancel]

def periods (f : G → H) : AddSubgroup G where
  carrier := {v | ∀ x, f (x + v) = f x}
  zero_mem' := by
    intro x
    rw [add_zero]
  add_mem' := by
    intro v w hv hw x
    change ∀ y, f (y + v) = f y at hv
    change ∀ y, f (y + w) = f y at hw
    change f (x + (v + w)) = f x
    rw [← add_assoc x v w, hw (x + v), hv x]
  neg_mem' := by
    intro v hv x
    change ∀ y, f (y + v) = f y at hv
    change f (x + (-v)) = f x
    have h := hv (x + (-v))
    have cancel : x + (-v) + v = x := by simp [add_assoc]
    rw [cancel] at h
    exact h.symm

theorem mem_periods (f : G → H) (v : G) :
    v ∈ periods f ↔ ∀ x, f (x + v) = f x :=
  Iff.rfl

theorem mem_periods_iff_delta (f : G → H) (v : G) :
    v ∈ periods f ↔ ∀ x, delta f v x = 0 := by
  constructor
  · intro h x
    unfold delta
    rw [(mem_periods f v).mp h x, sub_self]
  · intro h
    apply (mem_periods f v).mpr
    intro x
    exact sub_eq_zero.mp (h x)

-- Agreement on both readouts is equivalent to the intersection of periods.
theorem periods_pair (f g : G → H) :
    periods (fun x => (f x, g x)) = periods f ⊓ periods g := by
  ext v
  change (∀ x, (f (x + v), g (x + v)) = (f x, g x)) ↔
    ((∀ x, f (x + v) = f x) ∧ (∀ x, g (x + v) = g x))
  constructor
  · intro h
    exact ⟨fun x => congrArg Prod.fst (h x), fun x => congrArg Prod.snd (h x)⟩
  · intro h x
    rw [h.1 x, h.2 x]

def Preserves (P : AddSubgroup G) (F : G → G) : Prop :=
  ∀ x v, v ∈ P → delta F v x ∈ P

theorem preserves_inf (P R : AddSubgroup G) (F : G → G)
    (hP : Preserves P F) (hR : Preserves R F) : Preserves (P ⊓ R) F := by
  intro x v hv
  change v ∈ P ∧ v ∈ R at hv
  change delta F v x ∈ P ∧ delta F v x ∈ R
  exact ⟨hP x v hv.1, hR x v hv.2⟩

#print axioms delta_cocycle
#print axioms periods
#print axioms mem_periods_iff_delta
#print axioms periods_pair
#print axioms preserves_inf

end UCFH.PeriodMathlib
