import Mathlib.Tactic

namespace GSD23.ShapeRegret

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Weighted depth, or the linear transfer for a supplied signal vector. -/
noncomputable def score (w v : I → ℝ) : ℝ := ∑ i, w i * v i

noncomputable def gap (w u : I → ℝ) : ℝ := ∑ i, |w i-u i|

theorem subtraction (w u v : I → ℝ) :
    score w v - score u v = ∑ i, (w i-u i)*v i := by
  simp only [score, sub_mul, Finset.sum_sub_distrib]

/-- Shift the depth vector by its midpoint; normalization cancels the shift. -/
theorem centered_cost (w u v : I → ℝ) (hw : ∑ i, w i = 1) (hu : ∑ i, u i = 1)
    (H : ℝ) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ H) (hH : 1 ≤ H)
    (ε : ℝ) (hε : gap w u ≤ ε) :
    |score w v - score u v| ≤ (H-1)*ε/2 := by
  have hz : ∑ i, (w i-u i) = 0 := by simp [Finset.sum_sub_distrib, hw, hu]
  let c := (1+H)/2
  have hc : ∑ i, (w i-u i)*(v i-c) = ∑ i, (w i-u i)*v i := by
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz]
  rw [subtraction, ← hc]
  calc
    _ ≤ ∑ i, |(w i-u i)*(v i-c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i-u i| *((H-1)/2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_le]
      constructor <;> dsimp [c] <;> linarith [(hv i).1, (hv i).2]
    _ ≤ (H-1)*ε/2 := by
      rw [← Finset.sum_mul]
      change gap w u * ((H-1)/2) ≤ _
      have h := mul_le_mul_of_nonneg_right hε (show 0 ≤ (H-1)/2 by linarith)
      linarith

/-- Comparing the two supplied trees costs the centered uncertainty twice.
Only the nominal optimizer property is used. -/
theorem shape_regret (w u v t : I → ℝ) (hw : ∑ i, w i = 1) (hu : ∑ i, u i = 1)
    (H ε : ℝ) (hH : 1 ≤ H) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ H)
    (ht : ∀ i, 1 ≤ t i ∧ t i ≤ H) (hε : gap w u ≤ ε) (hopt : score u v ≤ score u t) :
    score w v - score w t ≤ (H-1)*ε := by
  have hv' := (abs_le.mp (centered_cost w u v hw hu H hv hH ε hε)).2
  have ht' := (abs_le.mp (centered_cost w u t hw hu H ht hH ε hε)).1
  linarith

/-- Strict nominal margin against every other entry gives uniqueness under
the true weights. Neither finiteness nor membership checking is needed once
the candidate and certified comparisons are supplied. -/
theorem strict_margin {T : Type*} (w u : I → ℝ) (depth : T → I → ℝ) (t : T)
    (hw : ∑ i, w i = 1) (hu : ∑ i, u i = 1) (H ε : ℝ) (hH : 1 ≤ H)
    (hdepth : ∀ x i, 1 ≤ depth x i ∧ depth x i ≤ H) (hε : gap w u ≤ ε)
    (margin : ∀ x, x ≠ t → (H-1)*ε < score u (depth x)-score u (depth t)) :
    ∀ x, x ≠ t → score w (depth t) < score w (depth x) := by
  intro x hx
  have ht := (abs_le.mp (centered_cost w u (depth t) hw hu H (hdepth t) hH ε hε)).2
  have hx' := (abs_le.mp (centered_cost w u (depth x) hw hu H (hdepth x) hH ε hε)).1
  linarith [margin x hx]

/-- Right topology does not remove the bias from using the estimated
weights as the actual linear functional. -/
theorem transfer_bias (w u x : I → ℝ) (M ε : ℝ) (hM : 0 ≤ M)
    (hx : ∀ i, |x i| ≤ M) (hε : gap w u ≤ ε) :
    |score w x - score u x| ≤ M*ε := by
  rw [subtraction]
  calc
    _ ≤ ∑ i, |(w i-u i)*x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i-u i| *M := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_comm M ε]
      exact mul_le_mul_of_nonneg_right hε hM

end GSD23.ShapeRegret
