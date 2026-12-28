import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! AI-X02: complement-only updates cannot repair changed old coefficients. -/
namespace GSD43.ProjectionDrift

open scoped BigOperators RealInnerProductSpace

section Linear
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]

/-- A complement update in the kernel fixes the old projected coefficient. -/
theorem complement_keeps_projection (P : V →ₗ[ℝ] U) (old update : V)
    (hc : P update = 0) : P (old + update) = P old := by
  rw [map_add, hc, add_zero]

/-- In the unrestricted kernel-update model, agreement of the projections
is both necessary and sufficient for exact coefficient recovery. -/
theorem complement_recovery_iff (P : V →ₗ[ℝ] U) (old target : V) :
    (∃ c, P c = 0 ∧ old + c = target) ↔ P old = P target := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact (complement_keeps_projection P old c hc).symm
  · intro h
    refine ⟨target-old,?_ ,?_⟩
    · rw [map_sub, h, sub_self]
    · abel

/-- If the old projection of the base target was correct, an added drift
with nonzero projected component defeats every kernel update. -/
theorem shifted_projection_unreachable (P : V →ₗ[ℝ] U) (old baseline δ : V)
    (hOld : P baseline = P old) (hd : P δ ≠ 0) :
    ¬ ∃ c, P c = 0 ∧ old+c = baseline+δ := by
  intro h
  have e := (complement_recovery_iff P old (baseline+δ)).mp h
  rw [map_add, hOld] at e
  exact hd (by apply add_left_cancel (a := P old); simpa only [add_zero] using e.symm)

end Linear

section RealNorm
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A unit old-direction shift creates a Euclidean coefficient error of
at least one. Neither the pre-shift residual nor any complementary
correction has a component in this direction. -/
theorem orthogonal_unit_error (old baseline δ c : V) (unit : ‖δ‖ = 1)
    (hBase : ⟪δ, baseline-old⟫_ℝ = 0) (hComp : ⟪δ,c⟫_ℝ = 0) :
    1 ≤ ‖(baseline+δ)-(old+c)‖ := by
  have sid : (baseline+δ)-(old+c) = ((baseline-old)+δ)-c := by abel
  have err : ⟪δ, (baseline+δ)-(old+c)⟫_ℝ = 1 := by
    rw [sid, inner_sub_right, inner_add_right, hBase, hComp, real_inner_self_eq_norm_sq, unit]
    norm_num
  have hb := abs_real_inner_le_norm δ ((baseline+δ)-(old+c))
  simpa only [err, abs_of_nonneg (zero_le_one : (0:ℝ) ≤ 1), unit, one_mul] using hb

end RealNorm

noncomputable def normalizedOrbit {J : Type*} [DecidableEq J] (s : Finset J) :
    EuclideanSpace ℝ J :=
  fun j => if j ∈ s then 1 / Real.sqrt (s.card : ℝ) else 0

/-- The normalized all-ones orbit column used for the archived unit drift
has norm one for any nonempty coefficient orbit. This checks the exact
table normalization, not a floating-point basis computation. -/
theorem normalized_orbit_unit {J : Type*} [Fintype J] [DecidableEq J]
    (s : Finset J) (hs : s.Nonempty) : ‖normalizedOrbit s‖ = 1 := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hs)
  have hr : 0 < Real.sqrt (s.card : ℝ) := Real.sqrt_pos.mpr hn
  rw [EuclideanSpace.norm_eq]
  have each (j : J) :
      ‖normalizedOrbit s j‖ ^ 2 =
        if j ∈ s then (1/Real.sqrt (s.card : ℝ)) ^ 2 else 0 := by
    unfold normalizedOrbit
    by_cases h : j ∈ s
    · simp [h, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one hr.le)]
    · simp [h]
  simp_rw [each]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_pow,
    one_pow, Real.sq_sqrt hn.le, mul_one_div, div_self (ne_of_gt hn), Real.sqrt_one]

end GSD43.ProjectionDrift
