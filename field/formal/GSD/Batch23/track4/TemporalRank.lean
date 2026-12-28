import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Prod
import Lean.Elab.Tactic.Omega

/- C75/G1. After a known schedule is pulled back to the initial state,
write G for the supplied stack of readouts and b for its fixed offset.
An encoder may be any function, not just a linear or uniform one. -/
namespace GSD.B23.TemporalRank

open Module FiniteDimensional

variable {X Y Z : Type*}
  [AddCommGroup X] [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X]
  [AddCommGroup Y] [Module (ZMod 2) Y]
  [AddCommGroup Z] [Module (ZMod 2) Z]

/-- Minimum fixed-length binary message size for an exact, one-shot readout. -/
theorem fixed_readout_iff (G : X →ₗ[ZMod 2] Y) (b : Y) (m : ℕ) :
    (∃ e : X → (Fin m → ZMod 2), ∃ d : (Fin m → ZMod 2) → Y,
      ∀ x, d (e x) = G x + b) ↔ finrank (ZMod 2) (LinearMap.range G) ≤ m := by
  classical
  let r := finrank (ZMod 2) (LinearMap.range G)
  let B := (FiniteDimensional.finBasis (ZMod 2) (LinearMap.range G)).equivFun
  constructor
  · rintro ⟨e, d, h⟩
    let lift : (Fin r → ZMod 2) → X :=
      fun v => Function.surjInv G.surjective_rangeRestrict (B.symm v)
    have hLift (v : Fin r → ZMod 2) : G.rangeRestrict (lift v) = B.symm v :=
      Function.surjInv_eq G.surjective_rangeRestrict _
    have hinj : Function.Injective (e ∘ lift) := by
      intro v w hEq
      have hAb : G (lift v) + b = G (lift w) + b := by rw [← h, ← h]; exact congrArg d hEq
      have hR : G.rangeRestrict (lift v) = G.rangeRestrict (lift w) :=
        Subtype.ext (add_right_cancel hAb)
      rw [hLift, hLift] at hR
      exact B.symm.injective hR
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard
  · intro hr
    let e : X → Fin m → ZMod 2 :=
      fun x j => if hj : j.val < r then B (G.rangeRestrict x) ⟨j.val, hj⟩ else 0
    let d : (Fin m → ZMod 2) → Y :=
      fun v => (B.symm (fun j : Fin r => v ⟨j.val, j.isLt.trans_le hr⟩) : (LinearMap.range G)) + b
    refine ⟨e, d, fun x => ?_⟩
    have hfun : (fun j : Fin r => e x ⟨j.val, j.isLt.trans_le hr⟩) = B (G.rangeRestrict x) := by
      funext j
      simp [e, j.isLt]
    simp only [d, hfun, LinearEquiv.symm_apply_apply]
    rfl

/-- Given an old linear record P, the optimal additional fixed bit length
is the rank of G restricted to the kernel of P. All old-record fibers
are translates of that kernel. -/
theorem retained_readout_iff (G : X →ₗ[ZMod 2] Y) (P : X →ₗ[ZMod 2] Z)
    (b : Y) (m : ℕ) :
    (∃ e : X → (Fin m → ZMod 2), ∃ d : Z → (Fin m → ZMod 2) → Y,
      ∀ x, d (P x) (e x) = G x + b) ↔
      finrank (ZMod 2) (LinearMap.range (G.comp (LinearMap.ker P).subtype)) ≤ m := by
  classical
  let H := G.comp (LinearMap.ker P).subtype
  constructor
  · rintro ⟨e, d, h⟩
    apply (fixed_readout_iff H b m).mp
    refine ⟨fun x => e x, d 0, fun x => ?_⟩
    simpa only [H, LinearMap.comp_apply, Submodule.subtype_apply,
      show P (x : X) = 0 from x.property] using h x
  · intro hm
    obtain ⟨e, d, h⟩ := (fixed_readout_iff H b m).mpr hm
    let center : (LinearMap.range P) → X := Function.surjInv P.surjective_rangeRestrict
    have hcenter (z : (LinearMap.range P)) : P (center z) = z :=
      congrArg Subtype.val (Function.surjInv_eq P.surjective_rangeRestrict z)
    let rem (x : X) : (LinearMap.ker P) := ⟨x - center (P.rangeRestrict x), by
      rw [LinearMap.mem_ker, map_sub, hcenter]
      exact sub_self (P x)⟩
    refine ⟨fun x => e (rem x),
      fun z w => if hz : z ∈ (LinearMap.range P) then d w + G (center ⟨z, hz⟩) else 0, ?_⟩
    intro x
    have hx : P x ∈ (LinearMap.range P) := ⟨x, rfl⟩
    change (if hz : P x ∈ (LinearMap.range P) then d (e (rem x)) + G (center ⟨P x, hz⟩) else 0) = _
    rw [dif_pos hx, h]
    change G (x - center (P.rangeRestrict x)) + b + G (center (P.rangeRestrict x)) = G x + b
    rw [map_sub, add_right_comm, sub_add_cancel]

/-- The restriction to an old-record fiber has rank equal to the stacked
rank minus the old rank. Here the stack map is the paired output of G and P. -/
theorem retained_rank_gap (G : X →ₗ[ZMod 2] Y) (P : X →ₗ[ZMod 2] Z) :
    finrank (ZMod 2) (LinearMap.range (G.comp (LinearMap.ker P).subtype)) =
      finrank (ZMod 2) (LinearMap.range (G.prod P)) -
        finrank (ZMod 2) (LinearMap.range P) := by
  let H := G.comp (LinearMap.ker P).subtype
  let I := LinearMap.ker G ⊓ LinearMap.ker P
  have hker : LinearMap.ker H = I.comap (LinearMap.ker P).subtype := by
    dsimp only [H]
    rw [LinearMap.ker_comp]
    simp only [I, Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  have h1 := H.finrank_range_add_finrank_ker
  have h2 := (G.prod P).finrank_range_add_finrank_ker
  have h3 := P.finrank_range_add_finrank_ker
  have hd := (Submodule.comapSubtypeEquivOfLe (show I ≤ LinearMap.ker P from inf_le_right)).finrank_eq
  rw [hker, hd] at h1
  rw [LinearMap.ker_prod] at h2
  change finrank (ZMod 2) (LinearMap.range (G.prod P)) + finrank (ZMod 2) I = _ at h2
  change finrank (ZMod 2) (LinearMap.range H) = _
  omega

theorem retained_stack_rank_iff (G : X →ₗ[ZMod 2] Y) (P : X →ₗ[ZMod 2] Z)
    (b : Y) (m : ℕ) :
    (∃ e : X → (Fin m → ZMod 2), ∃ d : Z → (Fin m → ZMod 2) → Y,
      ∀ x, d (P x) (e x) = G x + b) ↔
    finrank (ZMod 2) (LinearMap.range (G.prod P)) -
      finrank (ZMod 2) (LinearMap.range P) ≤ m := by
  rw [retained_readout_iff, retained_rank_gap]

end GSD.B23.TemporalRank
