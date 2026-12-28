import MathlibTranslationBinaryBits

namespace UCFH.LinearFiberPatch

open UCFH.TranslationBinaryBits

variable {J O : Type*} [AddCommGroup J] [AddCommGroup O]
variable [Module (ZMod 2) J] [Module (ZMod 2) O]
variable [FiniteDimensional (ZMod 2) J]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable def sectionOf (L : J →ₗ[ZMod 2] O)
    (hs : Function.Surjective L) (o : O) : J := Classical.choose (hs o)

theorem sectionOf_spec (L : J →ₗ[ZMod 2] O) (hs : Function.Surjective L) (o : O) :
    L (sectionOf L hs o) = o := Classical.choose_spec (hs o)

noncomputable def residual (L : J →ₗ[ZMod 2] O) (hs : Function.Surjective L)
    (j : J) : LinearMap.ker L :=
  ⟨j - sectionOf L hs (L j), LinearMap.mem_ker.mpr (by rw [map_sub, sectionOf_spec, sub_self])⟩

noncomputable def kerCoordinates (L : J →ₗ[ZMod 2] O) :
    LinearMap.ker L ≃ Bits (FiniteDimensional.finrank (ZMod 2) (LinearMap.ker L)) :=
  (FiniteDimensional.finBasis (ZMod 2) (LinearMap.ker L)).equivFun.toEquiv

noncomputable def optimalPatch (L : J →ₗ[ZMod 2] O) (hs : Function.Surjective L)
    (j : J) : Bits (FiniteDimensional.finrank (ZMod 2) (LinearMap.ker L)) :=
  kerCoordinates L (residual L hs j)

noncomputable def combine (L : J →ₗ[ZMod 2] O) (hs : Function.Surjective L)
    (o : O) (p : Bits (FiniteDimensional.finrank (ZMod 2) (LinearMap.ker L))) : J :=
  (kerCoordinates L).symm p + sectionOf L hs o

theorem combine_optimalPatch (L : J →ₗ[ZMod 2] O) (hs : Function.Surjective L)
    (j : J) : combine L hs (L j) (optimalPatch L hs j) = j := by
  unfold combine optimalPatch
  rw [Equiv.symm_apply_apply]
  change j - sectionOf L hs (L j) + sectionOf L hs (L j) = j
  exact sub_add_cancel _ _

theorem patch_width_lower (L : J →ₗ[ZMod 2] O) (b : Nat) (patch : J → Bits b)
    (h : ∀ x y, L x = L y → patch x = patch y → x = y) :
    FiniteDimensional.finrank (ZMod 2) (LinearMap.ker L) ≤ b := by
  have hi : Function.Injective (fun k : LinearMap.ker L => patch k.val) := by
    intro x y hpatch
    apply Subtype.ext
    apply h _ _ _ hpatch
    exact (LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm
  have hc := Fintype.card_le_of_injective _
    (hi.comp (kerCoordinates L).symm.injective)
  apply two_pow_exp_le
  simpa [Bits, Fintype.card_fun, ZMod.card] using hc

theorem raw_patch_width_lower {X : Type*} (L : J →ₗ[ZMod 2] O)
    (q : X → J) (hq : Function.Surjective q) (b : Nat) (patch : X → Bits b)
    (h : ∀ x y, L (q x) = L (q y) → patch x = patch y → q x = q y) :
    FiniteDimensional.finrank (ZMod 2) (LinearMap.ker L) ≤ b := by
  let r : J → X := fun j => Classical.choose (hq j)
  have hr (j : J) : q (r j) = j := Classical.choose_spec (hq j)
  apply patch_width_lower L b (fun j => patch (r j))
  intro x y ho hp
  have he := h (r x) (r y) (by rw [hr, hr]; exact ho) hp
  simpa only [hr] using he

#print axioms combine_optimalPatch
#print axioms patch_width_lower
#print axioms raw_patch_width_lower

end UCFH.LinearFiberPatch
