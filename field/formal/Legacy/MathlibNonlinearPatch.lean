import MathlibLinearFiberPatch
import MathlibTranslationStateCount

namespace UCFH.NonlinearPatch

open UCFH.ZModPeriod UCFH.TranslationMinimum UCFH.TranslationCardinality
open UCFH.TranslationStateCount UCFH.TranslationBinaryBits UCFH.LinearFiberPatch

variable {V H : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable [FiniteDimensional (ZMod 2) V]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev joint (f g : V → H) := fun x => (f x, g x)

def projection (f g : V → H) :
    AlgebraicState (p := 2) (joint f g) →ₗ[ZMod 2] AlgebraicState (p := 2) f :=
  (periodSubmodule (p := 2) (joint f g)).liftQ (periodSubmodule (p := 2) f).mkQ (by
    intro v hv
    apply LinearMap.mem_ker.mpr
    change algEnc (p := 2) f v = 0
    have hp := (mem_periodSubmodule (p := 2) (joint f g) v).mp hv
    have hf := (mem_periodSubmodule (p := 2) f v).mpr (fun x => congrArg Prod.fst (hp x))
    have hq := (algEnc_eq_iff (p := 2) f 0 v).mpr (by simpa using hf)
    exact hq.symm)

theorem projection_enc (f g : V → H) (x : V) :
    projection f g (algEnc (p := 2) (joint f g) x) = algEnc (p := 2) f x := rfl

theorem projection_surj (f g : V → H) : Function.Surjective (projection f g) := by
  intro o
  rcases (Submodule.Quotient.mk_surjective (p := periodSubmodule (p := 2) f)) o with ⟨x, rfl⟩
  exact ⟨algEnc (p := 2) (joint f g) x, projection_enc f g x⟩

noncomputable abbrev patchWidth (f g : V → H) :=
  FiniteDimensional.finrank (ZMod 2) (LinearMap.ker (projection f g))

theorem patchWidth_formula (f g : V → H) :
    patchWidth f g =
      FiniteDimensional.finrank (ZMod 2) (periodSubmodule (p := 2) f) -
        FiniteDimensional.finrank (ZMod 2)
          ↥(periodSubmodule (p := 2) f ⊓ periodSubmodule (p := 2) g) := by
  have h := LinearMap.finrank_range_add_finrank_ker (projection f g)
  rw [LinearMap.range_eq_top.mpr (projection_surj f g)] at h
  simp at h
  change width f + patchWidth f g = width (joint f g) at h
  have h₃ := Submodule.finrank_quotient_add_finrank (periodSubmodule (p := 2) f)
  have h₄ := Submodule.finrank_quotient_add_finrank (periodSubmodule (p := 2) (joint f g))
  change width f + _ = _ at h₃
  change width (joint f g) + _ = _ at h₄
  rw [show periodSubmodule (p := 2) (joint f g) = _ from periodSubmodule_pair f g] at h₄
  omega

theorem raw_operational_patch_lower (f g : V → H) (b : Nat) (patch : V → Bits b)
    (step : V → (AlgebraicState (p := 2) f × Bits b) → AlgebraicState (p := 2) f × Bits b)
    (readC : (AlgebraicState (p := 2) f × Bits b) → H × H)
    (hs : ∀ x v, step v (algEnc (p := 2) f x, patch x) =
      (algEnc (p := 2) f (x+v), patch (x+v)))
    (hr : ∀ x, readC (algEnc (p := 2) f x, patch x) = joint f g x) :
    patchWidth f g ≤ b := by
  apply raw_patch_width_lower (projection f g) (algEnc (p := 2) (joint f g))
    (Submodule.Quotient.mk_surjective (p := periodSubmodule (p := 2) (joint f g))) b patch
  intro x y ho hp
  rw [projection_enc, projection_enc] at ho
  have hcode : (algEnc (p := 2) f x, patch x) = (algEnc (p := 2) f y, patch y) := Prod.ext ho hp
  have he := exact_codes_collide (joint f g) (fun x => (algEnc (p := 2) f x, patch x))
    step readC hs hr hcode
  exact (algEnc_eq_iff (p := 2) (joint f g) x y).mpr
    ((same_iff_period (p := 2) (joint f g) x y).mp he)

theorem patch_reconstructs_joint (f g : V → H) :
    ∃ (patch : V → Bits (patchWidth f g))
      (recover : AlgebraicState (p := 2) f → Bits (patchWidth f g) →
        AlgebraicState (p := 2) (joint f g)),
      ∀ x, recover (algEnc (p := 2) f x) (patch x) = algEnc (p := 2) (joint f g) x := by
  refine ⟨fun x => optimalPatch (projection f g) (projection_surj f g)
    (algEnc (p := 2) (joint f g) x), combine (projection f g) (projection_surj f g), ?_⟩
  intro x
  rw [← projection_enc f g x]
  exact combine_optimalPatch (projection f g) (projection_surj f g) _

#print axioms projection_enc
#print axioms projection_surj
#print axioms patchWidth_formula
#print axioms raw_operational_patch_lower
#print axioms patch_reconstructs_joint

end UCFH.NonlinearPatch
