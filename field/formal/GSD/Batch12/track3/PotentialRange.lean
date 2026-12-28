import Mathlib.Tactic.Linarith

namespace GSD.B12.Development.Potential

variable {V : Type*}
def Feasible (d : V → V → ℚ) (x : V → ℚ) := ∀ i j, x j - x i ≤ d i j

theorem distance_row_feasible (d : V → V → ℚ)
    (tri : ∀ i j k, d i k ≤ d i j + d j k) (s : V) : Feasible d (d s) := by
  intro i j
  linarith [tri s i j]

theorem exact_difference_interval (d : V → V → ℚ)
    (tri : ∀ i j k, d i k ≤ d i j + d j k) (zero : ∀ i, d i i = 0)
    (s t : V) (a : ℚ) :
    (∃ x, Feasible d x ∧ x t - x s = a) ↔ -d t s ≤ a ∧ a ≤ d s t := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor <;> linarith [hx t s, hx s t]
  · rintro ⟨lo, hi⟩
    let x := fun j => min (d s j) (a + d t j)
    have hfeas : Feasible d x := by
      intro i j
      change min (d s j) (a + d t j) - min (d s i) (a + d t i) ≤ d i j
      rcases le_total (d s i) (a + d t i) with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (d s j) (a + d t j), tri s i j]
      · rw [min_eq_right h]
        linarith [min_le_right (d s j) (a + d t j), tri t i j]
    refine ⟨x, hfeas, ?_⟩
    change min (d s t) (a + d t t) - min (d s s) (a + d t s) = a
    rw [zero t, zero s, add_zero, min_eq_right hi, min_eq_left (by linarith : 0 ≤ a + d t s), sub_zero]

theorem new_edge_admissible (d : V → V → ℚ)
    (tri : ∀ i j k, d i k ≤ d i j + d j k) (zero : ∀ i, d i i = 0)
    (u v : V) (cost : ℚ) :
    (∃ x, Feasible d x ∧ x v - x u ≤ cost) ↔ 0 ≤ d v u + cost := by
  constructor
  · rintro ⟨x,h,hc⟩
    linarith [h v u]
  · intro h
    refine ⟨d v, distance_row_feasible d tri v, ?_⟩
    rw [zero v]
    linarith

end GSD.B12.Development.Potential
