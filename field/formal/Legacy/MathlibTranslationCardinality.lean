import MathlibTranslationMinimum
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.ZMod.Basic

namespace UCFH.TranslationCardinality

open UCFH.ZModPeriod UCFH.TranslationMinimum
variable {p : ℕ} [NeZero p]
variable {V H : Type*} [AddCommGroup V] [Module (ZMod p) V]

abbrev AlgebraicState (f : V → H) := V ⧸ periodSubmodule (p := p) f

def algEnc (f : V → H) (x : V) : AlgebraicState (p := p) f :=
  Submodule.Quotient.mk x

theorem algEnc_eq_iff (f : V → H) (x y : V) :
    algEnc (p := p) f x = algEnc (p := p) f y ↔ y - x ∈ periodSubmodule (p := p) f := by
  change (Submodule.Quotient.mk x : AlgebraicState (p := p) f) =
    Submodule.Quotient.mk y ↔ _
  first
  | exact Submodule.Quotient.eq
  | exact Submodule.Quotient.eq _
  | rw [Submodule.Quotient.eq]
    constructor
    · intro h
      have hn := (periodSubmodule (p := p) f).neg_mem h
      simpa only [neg_sub] using hn
    · intro h
      have hn := (periodSubmodule (p := p) f).neg_mem h
      simpa only [neg_sub] using hn

def toAlg (f : V → H) : State f → AlgebraicState (p := p) f :=
  Quotient.lift (algEnc (p := p) f) (by
    intro x y h
    exact (algEnc_eq_iff (p := p) f x y).mpr ((same_iff_period (p := p) f x y).mp h))

theorem toAlg_injective (f : V → H) : Function.Injective (toAlg (p := p) f) := by
  intro s t
  refine Quotient.inductionOn₂ s t ?_
  intro x y h
  have hp := (algEnc_eq_iff (p := p) f x y).mp h
  exact (enc_eq_iff_period (p := p) f x y).mpr hp

theorem toAlg_surjective (f : V → H) : Function.Surjective (toAlg (p := p) f) := by
  intro t
  have hs : Function.Surjective (algEnc (p := p) f) := by
    first
    | exact Submodule.Quotient.mk_surjective _
    | exact Submodule.Quotient.mk_surjective
    | intro z
      exact Quotient.inductionOn z (fun x => ⟨x, rfl⟩)
  rcases hs t with ⟨x, rfl⟩
  exact ⟨enc f x, rfl⟩

noncomputable def stateEquiv (f : V → H) : State f ≃ AlgebraicState (p := p) f :=
  Equiv.ofBijective _ ⟨toAlg_injective (p := p) f, toAlg_surjective (p := p) f⟩

#print axioms algEnc_eq_iff
#print axioms toAlg_injective
#print axioms toAlg_surjective
#print axioms stateEquiv

end UCFH.TranslationCardinality
