import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace UCFH.Wave66

universe u
variable {I : Type u} [Fintype I]

def mass (a : I → ℚ) : ℚ := ∑ i : I, a i
def dist (a b : I → ℚ) : ℚ := ∑ i : I, |a i - b i|
def normalize (a : I → ℚ) (i : I) : ℚ := a i / mass a

theorem dist_swap (a b : I → ℚ) : dist a b = dist b a := by
  unfold dist
  exact Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _)

theorem mass_abs_sub_le (a b : I → ℚ) : |mass a - mass b| ≤ dist a b := by
  unfold mass dist
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem normalized_dist_bound_one (a b : I → ℚ)
    (hb : ∀ i, 0 ≤ b i) (hA : 0 < mass a) (hB : 0 < mass b) :
    dist (normalize a) (normalize b) ≤ (dist a b + |mass a - mass b|) / mass a := by
  let A := mass a
  let B := mass b
  have hc : B * |A⁻¹ - B⁻¹| = |A - B| / A := by
    have hv : B * (A⁻¹ - B⁻¹) = (B - A) / A := by
      field_simp [ne_of_gt hA, ne_of_gt hB] <;> ring
    calc
      B * |A⁻¹ - B⁻¹| = |B * (A⁻¹ - B⁻¹)| := by
        rw [abs_mul, abs_of_pos hB]
      _ = |A - B| / A := by rw [hv, abs_div, abs_of_pos hA, abs_sub_comm B A]
  have hi (i : I) : |normalize a i - normalize b i| ≤
      |a i - b i| / A + b i * |A⁻¹ - B⁻¹| := by
    change |a i / A - b i / B| ≤ _
    have he : a i / A - b i / B = (a i - b i) / A + b i * (A⁻¹ - B⁻¹) := by
      simp only [div_eq_mul_inv]
      ring
    rw [he]
    simpa only [abs_div, abs_of_pos hA, abs_mul, abs_of_nonneg (hb i)] using
      (abs_add ((a i - b i) / A) (b i * (A⁻¹ - B⁻¹)))
  calc
    dist (normalize a) (normalize b) ≤ ∑ i : I,
        (|a i - b i| / A + b i * |A⁻¹ - B⁻¹|) :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = dist a b / A + B * |A⁻¹ - B⁻¹| := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, dist, B, mass]
    _ = (dist a b + |mass a - mass b|) / mass a := by
      rw [hc, add_div]

theorem normalized_dist_bound (a b : I → ℚ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < mass a) (hB : 0 < mass b) :
    dist (normalize a) (normalize b) ≤ 2 * dist a b / max (mass a) (mass b) := by
  have done (u v : I → ℚ) (hv : ∀ i, 0 ≤ v i) (huv : 0 < mass u) (hvv : 0 < mass v) :
      dist (normalize u) (normalize v) ≤ 2 * dist u v / mass u := by
    apply (normalized_dist_bound_one u v hv huv hvv).trans
    apply div_le_div_of_nonneg_right _ huv.le
    have hm := mass_abs_sub_le u v
    linarith only [hm]
  by_cases h : mass a ≤ mass b
  · rw [max_eq_right h, dist_swap (normalize a) (normalize b), dist_swap a b]
    exact done b a ha hB hA
  · rw [max_eq_left (le_of_not_ge h)]
    exact done a b hb hA hB

#print axioms mass_abs_sub_le
#print axioms normalized_dist_bound_one
#print axioms normalized_dist_bound

end UCFH.Wave66
