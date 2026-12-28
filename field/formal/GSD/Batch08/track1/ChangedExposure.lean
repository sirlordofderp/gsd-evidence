import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace GSD8.ChangedExposure

def predictionLoss (a b v w z : ℝ) := a*(v-z)^2+b*(w-z)^2

theorem optimal_merge_loss (a b v w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let minimum := a*b*(v-w)^2/(a+b)
    (∀ z, minimum ≤ predictionLoss a b v w z) ∧
      predictionLoss a b v w ((a*v+b*w)/(a+b)) = minimum := by
  dsimp
  have h : 0 < a+b := by linarith
  constructor
  · intro z
    apply (div_le_iff h).mpr
    unfold predictionLoss
    nlinarith [sq_nonneg (a*(v-z)+b*(w-z))]
  · unfold predictionLoss
    field_simp
    ring

/-- If every positive merge fraction up to one obeys the bound, the sharp pairwise 
lower bound follows. No assumption about the infimum being attained. -/
theorem rare_merge_lower_bound (pi pj qi qj dv dw B : ℝ)
    (hpi : 0 < pi) (hpj : 0 < pj) (hqi : 0 < qi) (hqj : 0 < qj)
    (h : ∀ η : ℝ, 0 < η → η ≤ 1 →
     η*qi*qj*dw^2/(η*qi+qj) ≤ B*(η*pi*pj*dv^2/(η*pi+pj))) :
    qi*dw^2 ≤ B*pi*dv^2 := by
  let f : ℝ → ℝ := fun η => qi*qj*dw^2*(η*pi+pj) - B*pi*pj*dv^2*(η*qi+qj)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hh : ∀ η ∈ Set.Ioc (0:ℝ) 1, f η ≤ 0 := by
    intro η he
    obtain ⟨hp,hle⟩ := he
    have hp1 : 0 < η*qi+qj := by positivity
    have hp2 : 0 < η*pi+pj := by positivity
    have hl := h η hp hle
    rw [← mul_div_assoc, div_le_div_iff hp1 hp2] at hl
    have hh' : η*f η ≤ 0 := by dsimp [f]; nlinarith only [hl]
    exact nonpos_of_mul_nonpos_right hh' hp
  have hc : IsClosed {x | f x ≤ 0} := isClosed_le hf continuous_const
  have hz : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨le_rfl,by norm_num⟩
  have h0 := (closure_minimal hh hc) hz
  change f 0 ≤ 0 at h0
  dsimp [f] at h0
  have hh' : (pj*qj)*(qi*dw^2-B*pi*dv^2) ≤ 0 := by nlinarith only [h0]
  have hpos : 0 < pj*qj := mul_pos hpj hqj
  linarith [nonpos_of_mul_nonpos_right hh' hpos]

end GSD8.ChangedExposure
