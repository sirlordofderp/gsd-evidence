import Mathlib.Tactic

namespace GSD15.MidpointRows

/-- At a fixed prefix, the last performed and next unperformed events
straddle t; weak inequalities deliberately allow either ordering of ties. -/
theorem half_tick (n m : ℕ) (t : ℚ) (hm : m ≤ n) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (last : 0 < m → (m : ℚ) - 1/2 ≤ n*t)
    (next : m < n → (n:ℚ)*t ≤ m + 1/2) :
    |(m : ℚ) - n*t| ≤ 1/2 := by
  have nonneg : (0:ℚ) ≤ n*t := mul_nonneg (Nat.cast_nonneg _) ht
  have upper : (n:ℚ)*t ≤ n := by
    simpa using mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg n : (0:ℚ) ≤ n)
  apply abs_le.mpr
  constructor
  · by_cases h : m < n
    · linarith [next h]
    · have e : m = n := by omega
      subst m
      linarith
  · by_cases h : 0 < m
    · linarith [last h]
    · have e : m = 0 := by omega
      subst m
      simp only [Nat.cast_zero]
      linarith

/-- Propagate per-edge count deviations to a coordinate bound on a finite sum. -/
theorem row_radius (edges : List (ℚ × ℚ))
    (h : ∀ p ∈ edges, |p.1| ≤ 1/2) :
    |(edges.map (fun p => p.1 * p.2)).sum| ≤
      (edges.map (fun p => |p.2|/2)).sum := by
  induction edges with
  | nil => simp
  | cons p l ih =>
    have a := h p (by simp)
    have b := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add _ _).trans (add_le_add ?_ b)
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right a (abs_nonneg p.2)]

end GSD15.MidpointRows
