import Mathlib.Tactic
namespace GSD18.WorstEndpoint
def risk (e r : ℚ) := (1-e)*r + e/2
theorem clean_order (e r s : ℚ) (he : e ≤ 1) (h : r ≤ s) : risk e r ≤ risk e s := by
  unfold risk; nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h)]
theorem at_upper_endpoint (e hi r : ℚ) (hr : r ≤ 1/2) (he : e ≤ hi) :
    risk e r ≤ risk hi r := by
  unfold risk; nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hr)]
theorem minimax_value {P : Type} (clean : P → ℚ) (opt : P)
    (best : ∀ p, clean opt ≤ clean p) (hr : clean opt ≤ 1/2) (lo hi : ℚ)
    (interval : lo ≤ hi) (hhi : hi ≤ 1) :
    (∀ e, lo ≤ e → e ≤ hi → risk e (clean opt) ≤ risk hi (clean opt)) ∧
    (∀ p, ∃ e, lo ≤ e ∧ e ≤ hi ∧ risk hi (clean opt) ≤ risk e (clean p)) := by
  exact ⟨fun e _ he => at_upper_endpoint e hi _ hr he,
    fun p => ⟨hi,interval,le_rfl,clean_order hi _ _ hhi (best p)⟩⟩
end GSD18.WorstEndpoint
