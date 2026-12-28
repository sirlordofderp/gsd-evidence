import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Canonical T017, scalar consequence of the stated product formula.
The formula itself is not derived here from a physical resource model. -/
namespace GSD27.BlockSplit

/-- A single normalized block factor from T017; q denotes the ratio r/N. -/
noncomputable def factor (h q : ℝ) (k : ℕ) : ℝ := 1 + h * (1 - q^k)

/-- The complete gap in the normalized factors. -/
theorem split_gap (h q : ℝ) (u v : ℕ) :
    factor h q u * factor h q v - factor h q (u+v) =
      h * (1+h) * (1-q^u) * (1-q^v) := by
  simp only [factor, pow_add]
  ring

/-- At strictly positive horizon, nonempty pieces and subunit retention, a
split strictly increases the cost factor; the command schedule is not priced. -/
theorem split_strict {h q : ℝ} (hh : 0 < h) (hq : 0 ≤ q) (hql : q < 1)
    {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    factor h q (u+v) < factor h q u * factor h q v := by
  apply sub_pos.mp
  rw [split_gap]
  exact mul_pos (mul_pos (mul_pos hh (add_pos zero_lt_one hh))
    (sub_pos.mpr (pow_lt_one hq hql hu))) (sub_pos.mpr (pow_lt_one hq hql hv))

/-- Zero horizon and unity retention are both genuine degeneracies. -/
theorem no_contrast (h q : ℝ) (u v : ℕ) :
    (factor 0 q u * factor 0 q v = factor 0 q (u+v)) ∧
    (factor h 1 u * factor h 1 v = factor h 1 (u+v)) := by
  simp [factor]

/-- The common positive factor, containing N^k and any other independent block
factors, preserves strictness. -/
theorem product_split_strict {N r H C : ℝ} (hn : 0 < N) (hr : 0 ≤ r) (hlt : r < N)
    (hh : 0 < H) (hc : 0 < C) {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    C * factor H (r/N) (u+v) < C * (factor H (r/N) u * factor H (r/N) v) := by
  exact mul_lt_mul_of_pos_left
    (split_strict hh (div_nonneg hr hn.le) ((div_lt_one hn).mpr hlt) hu hv) hc

/-- Remaining blocks cannot zero out a strict split gap at an allowed ratio. -/
theorem remaining_positive {h q : ℝ} (hh : 0 ≤ h) (hq : 0 ≤ q) (hql : q ≤ 1)
    (rest : List ℕ) : 0 < (rest.map (factor h q)).prod := by
  induction rest with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons]
    apply mul_pos _ ih
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hh (sub_nonneg.mpr (pow_le_one k hq hql)))

/-- Strictness for the full closed-form product, not merely the changed factors. -/
theorem full_product_split {N r H : ℝ} (hn : 0 < N) (hr : 0 ≤ r) (hlt : r < N)
    (hh : 0 < H) (k : ℕ) (rest : List ℕ) {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (N^k * (rest.map (factor H (r/N))).prod) * factor H (r/N) (u+v) <
      (N^k * (rest.map (factor H (r/N))).prod) * (factor H (r/N) u * factor H (r/N) v) := by
  apply product_split_strict hn hr hlt hh _ hu hv
  exact mul_pos (pow_pos hn k)
    (remaining_positive hh.le (div_nonneg hr hn.le) ((div_lt_one hn).mpr hlt).le rest)

end GSD27.BlockSplit
