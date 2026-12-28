import Mathlib.Tactic

namespace GSD.B17.NilpotentGramian

-- Coordinates of the archived nilpotent two-dimensional Gramian.
noncomputable def xx (t : ℝ) : ℝ := t^3 / 3
noncomputable def xy (t : ℝ) : ℝ := t^2 / 2
noncomputable def yy (t : ℝ) : ℝ := t

theorem determinant (t : ℝ) : xx t * yy t - xy t ^ 2 = t^4 / 12 := by
  unfold xx xy yy
  ring

theorem square_decomposition (t a b : ℝ) :
    xx t * a^2 + 2 * xy t * a * b + yy t * b^2 =
    t * (b + t * a / 2)^2 + t^3 / 12 * a^2 := by
  unfold xx xy yy
  ring

theorem positive_definite (t a b : ℝ) (ht : 0 < t) (hn : a ≠ 0 ∨ b ≠ 0) :
    0 < xx t * a^2 + 2 * xy t * a * b + yy t * b^2 := by
  rw [square_decomposition]
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := hn.resolve_left (by simp)
    simpa using mul_pos ht (sq_pos_of_ne_zero hb)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (sq_nonneg _))
      (mul_pos (by positivity) (sq_pos_of_ne_zero ha))

theorem no_lost_direction (t a b : ℝ) (ht : 0 < t)
    (h₁ : xx t * a + xy t * b = 0) (h₂ : xy t * a + yy t * b = 0) :
    a = 0 ∧ b = 0 := by
  by_contra h
  have hn : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp h
  have hp := positive_definite t a b ht hn
  nlinarith only [hp, congrArg (fun v : ℝ => v * a) h₁, congrArg (fun v : ℝ => v * b) h₂]

end GSD.B17.NilpotentGramian
