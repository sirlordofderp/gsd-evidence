import StableLabelBudget
import Mathlib.Data.Fintype.Card

/-! Cardinality-minimal exact online engines are forced to commute with the
logical dynamics. No commutation assumption is imposed on the initialization. -/
namespace GSD38.MinimumSaturation
open GSD29.StableLabelBudget

variable {X A Q L : Type} {R : Q → Type}

private def response (m : Engine X A Q R L) (l : L) (w : List A) (q : Q) :=
  m.out (run m.step w l) q

theorem exact_minimum_forces_marked_equiv (f : A → X → X) (obs : X → (q : Q) → R q)
    (m : Engine X A Q R L) (ok : Valid f (fun x q r => r = obs x q) m)
    [Fintype (Rows f obs)] [Fintype L] (same : Fintype.card (Rows f obs) = Fintype.card L) :
    ∃! e : Rows f obs ≃ L,
      (∀ x, e (rowOf f obs x) = m.init x) ∧
      (∀ a r, e ((rowEngine f obs).step a r) = m.step a (e r)) ∧
      (∀ r q, m.out (e r) q = (rowEngine f obs).out r q) := by
  classical
  have atStart (x : X) : response m (m.init x) = (rowOf f obs x).val :=
    funext fun w => funext (ok x w)
  let pick (r : Rows f obs) := m.init r.property.choose
  have fromPick (r : Rows f obs) : response m (pick r) = r.val :=
    (atStart r.property.choose).trans r.property.choose_spec.symm
  have inject : Function.Injective pick :=
    fun x y h => Subtype.ext ((fromPick x).symm.trans ((congrArg (response m) h).trans (fromPick y)))
  have bij : Function.Bijective pick :=
    (Fintype.bijective_iff_injective_and_card pick).mpr ⟨inject,same⟩
  let e := Equiv.ofBijective pick bij
  have resp (r : Rows f obs) : response m (e r) = r.val := fromPick r
  have separates : Function.Injective (response m) := by
    intro x y h
    obtain ⟨r,rfl⟩ := e.surjective x
    obtain ⟨t,rfl⟩ := e.surjective y
    exact congrArg e (Subtype.ext ((resp r).symm.trans (h.trans (resp t))))
  have starts (x : X) : e (rowOf f obs x) = m.init x :=
    separates ((resp (rowOf f obs x)).trans (atStart x).symm)
  refine ⟨e, ⟨starts, ?_, ?_⟩, ?_⟩
  · intro a r
    apply separates
    rw [resp]
    funext w q
    exact (congrFun (congrFun (resp r) (a::w)) q).symm
  · intro r q
    exact congrFun (congrFun (resp r) []) q
  · intro g hg
    apply Equiv.ext
    rintro ⟨r,x,rfl⟩
    exact (hg.1 x).trans (starts x).symm

end GSD38.MinimumSaturation
