import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.IntegralClosure

/-! Archived C91/G1: the repeated-success functions of a calibrated likelihood
are its pointwise powers. This file concerns their algebraic span only. -/
namespace GSD.B19.LikelihoodPowerSpan
open Polynomial
open scoped BigOperators

variable {S K : Type*} [Field K]

/-- A likelihood has a monic annihilator exactly when its range is finite. -/
theorem integral_iff_finite_range (L : S → K) :
    IsIntegral K L ↔ (Set.range L).Finite := by
  classical
  constructor
  · rintro ⟨p, hm, hzero⟩
    apply (finite_setOf_isRoot hm.ne_zero).subset
    rintro a ⟨x, rfl⟩
    change aeval L p = 0 at hzero
    have hx := congrFun hzero x
    rwa [aeval_fn_apply] at hx
  · intro h
    let V := h.toFinset
    let p : Polynomial K := ∏ a ∈ V, (X - C a)
    refine ⟨p, monic_prod_of_monic V _ (fun a _ => monic_X_sub_C a), ?_⟩
    change aeval L p = 0
    ext x
    have hx : L x ∈ V := h.mem_toFinset.mpr ⟨x,rfl⟩
    rw [aeval_fn_apply]
    change eval (L x) p = 0
    simp only [p, eval_prod,
      eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hx (sub_self _)

/-- The span is taken over all exponents, including the normalized constant. -/
theorem power_span_iff_finite_range (L : S → K) :
    (Submodule.span K (Set.range fun n : ℕ => L ^ n)).FG ↔ (Set.range L).Finite := by
  rw [← integral_iff_finite_range]
  have e : Subalgebra.toSubmodule (Algebra.adjoin K ({L} : Set (S → K))) =
      Submodule.span K (Set.range fun n : ℕ => L ^ n) := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  rw [← e]
  exact ⟨fun h => IsIntegral.of_mem_of_fg _ h L (Algebra.subset_adjoin rfl),
    fun h => h.fg_adjoin_singleton⟩

end GSD.B19.LikelihoodPowerSpan
