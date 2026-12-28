import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.ZMod.Basic

namespace UCFH.ZModPeriod

variable {p : ℕ} [NeZero p]
variable {V H : Type*} [AddCommGroup V] [Module (ZMod p) V]

theorem natCast_smul_eq_nsmul (n : ℕ) (x : V) :
    (n : ZMod p) • x = n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, ih]
    simp only [add_nsmul, one_nsmul]

theorem zmod_smul_mem (P : AddSubgroup V) (a : ZMod p) {x : V}
    (hx : x ∈ P) : a • x ∈ P := by
  have hz : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  rw [← hz, natCast_smul_eq_nsmul]
  apply P.nsmul_mem hx

def liftAddSubgroup (P : AddSubgroup V) : Submodule (ZMod p) V where
  carrier := P.carrier
  zero_mem' := P.zero_mem
  add_mem' := P.add_mem
  smul_mem' := fun a _ hx => zmod_smul_mem P a hx

def additivePeriods (f : V → H) : AddSubgroup V where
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

def periodSubmodule (f : V → H) : Submodule (ZMod p) V :=
  liftAddSubgroup (additivePeriods f)

theorem mem_periodSubmodule (f : V → H) (v : V) :
    v ∈ periodSubmodule (p := p) f ↔ ∀ x, f (x + v) = f x :=
  Iff.rfl

theorem periodSubmodule_pair (f g : V → H) :
    periodSubmodule (p := p) (fun x => (f x, g x)) =
      periodSubmodule (p := p) f ⊓ periodSubmodule (p := p) g := by
  ext v
  change (∀ x, (f (x + v), g (x + v)) = (f x, g x)) ↔
    ((∀ x, f (x + v) = f x) ∧ (∀ x, g (x + v) = g x))
  constructor
  · intro h
    exact ⟨fun x => congrArg Prod.fst (h x), fun x => congrArg Prod.snd (h x)⟩
  · intro h x
    rw [h.1 x, h.2 x]

#print axioms natCast_smul_eq_nsmul
#print axioms zmod_smul_mem
#print axioms liftAddSubgroup
#print axioms periodSubmodule
#print axioms periodSubmodule_pair

end UCFH.ZModPeriod
