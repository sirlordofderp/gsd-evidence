import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- C55/G6. A supplied scalar affine witness evaluated on each state's feature
is zero on safe states and is positive on unsafe ones. Its value on the
reported exact mean is the weighted sum below for probability weights.
The separating witness itself is an assumption, not fitted from samples. -/
namespace GSD.B22.SupportScore

open scoped BigOperators

variable {X : Type*} [Fintype X]

def meanScore (w s : X → ℝ) : ℝ := ∑ x, w x * s x

theorem mean_zero_iff (w s : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, 0 ≤ s x) :
    meanScore w s = 0 ↔ ∀ x, 0 < s x → w x = 0 := by
  unfold meanScore
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hs i))]
  constructor
  · intro h x hx
    exact (mul_eq_zero.mp (h x (Finset.mem_univ _))).resolve_right hx.ne'
  · intro h x _
    by_cases hz : s x = 0
    · simp [hz]
    · simp [h x (lt_of_le_of_ne (hs x) (Ne.symm hz))]

/-- Unsafe mass, for a given set of states U. -/
def risk (w : X → ℝ) (U : Finset X) : ℝ := ∑ x ∈ U, w x

theorem margin_lower (w s : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, 0 ≤ s x)
    (U : Finset X) (m : ℝ) (hu : ∀ x ∈ U, m ≤ s x) :
    risk w U * m ≤ meanScore w s := by
  unfold risk meanScore
  rw [Finset.sum_mul]
  apply le_trans (Finset.sum_le_sum (s := U) (fun x hx => mul_le_mul_of_nonneg_left (hu x hx) (hw x)))
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  exact fun i _ _ => mul_nonneg (hw i) (hs i)

/-- Certified score errors of radius e strictly below half the margin
leave disjoint observations for zero and separated risk. -/
theorem separated_reads (w s : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, 0 ≤ s x)
    (U : Finset X) (m ρ e safeRead riskyRead : ℝ)
    (hu : ∀ x ∈ U, m ≤ s x) (hm : 0 ≤ m) (hρ : ρ ≤ risk w U)
    (he : 2*e < ρ*m) (hz : |safeRead - 0| ≤ e)
    (hr : |riskyRead - meanScore w s| ≤ e) : safeRead < riskyRead := by
  have hgap := (mul_le_mul_of_nonneg_right hρ hm).trans (margin_lower w s hw hs U m hu)
  have h0 := (abs_le.mp hz).2
  have h1 := (abs_le.mp hr).1
  linarith

/-- Two feasible states score 0 and b>0, with unsafe probability q. Even
when b and the noise bound are supplied, the same read can represent q=0
and arbitrarily small nonzero contamination. -/
theorem no_uniform_noisy_decision (b e : ℝ) (hb : 0 < b) (he : 0 < e) :
    ¬∃ D : ℝ → Prop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      ∀ read : ℝ, |read - q*b| ≤ e → (D read ↔ q = 0) := by
  rintro ⟨D, hd⟩
  have hzero : D 0 := (hd 0 le_rfl zero_le_one 0 (by simpa using he.le)).2 rfl
  let q := min 1 (e/b)
  have hq : 0 < q := lt_min zero_lt_one (div_pos he hb)
  have hsmall : q * b ≤ e := (le_div_iff hb).mp (min_le_right _ _)
  have hmatch : |(0:ℝ)-q*b| ≤ e := by
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hq.le hb.le)]
    exact hsmall
  exact hq.ne' ((hd q hq.le (min_le_left _ _) 0 hmatch).1 hzero)

end GSD.B22.SupportScore
