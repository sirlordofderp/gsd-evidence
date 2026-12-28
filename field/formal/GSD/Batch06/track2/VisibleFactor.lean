import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

namespace GSD.B06.VisibleFactor
open Set

/-- Single-column, scalar readout with two opposite exact factors. -/
theorem crossing (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = c) (h1 : f 1 = -c) :
    ∃ t ∈ Icc (0:ℝ) 1, |(f t)^2 - c^2| = c^2 := by
  have hmem : (0:ℝ) ∈ Icc (f 1) (f 0) := by
    rw [h1,h0]; exact ⟨by linarith, hc.le⟩
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hf hmem
  exact ⟨t, ht, by rw [hz]; simp [abs_of_nonneg (sq_nonneg c)]⟩

/-- Linear interpolation attains the lower envelope; endpoints are exactly c and -c. -/
theorem optimal_visible_line (c : ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = c ∧ f 1 = -c ∧
      ∀ t ∈ Icc (0:ℝ) 1, |(f t)^2 - c^2| ≤ c^2 := by
  refine ⟨fun t => c*(1-2*t), by fun_prop, by ring, by ring, ?_⟩
  intro t ht
  have h := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have h₂ : (1-2*t)^2 ≤ 1 := by nlinarith
  rw [mul_pow]; apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (1-2*t))]
  · nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg c), sq_nonneg c]

/-- A second live scalar column removes the barrier on the entire path. -/
theorem exact_padded_path (c : ℝ) :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
      f 0 = c ∧ g 0 = 0 ∧ f 1 = -c ∧ g 1 = 0 ∧
      ∀ t, (f t)^2+(g t)^2=c^2 := by
  refine ⟨fun t => c*Real.cos (Real.pi*t),fun t => c*Real.sin (Real.pi*t),
    by fun_prop, by fun_prop, by simp, by simp, by simp, by simp, ?_⟩
  intro t
  have h := Real.sin_sq_add_cos_sq (Real.pi*t)
  simp only [mul_pow]
  rw [← mul_add]; nlinarith

/-- Applied to the projected square matrix UᵀF, this locates a lost row direction
in every finite rank. It does not assert the full matrix minimax theorem. -/
theorem projected_singularity {n : Type*} [Fintype n] [DecidableEq n]
    (G : ℝ → Matrix n n ℝ) (hG : Continuous G)
    (ho : (G 0).det * (G 1).det < 0) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ v : n → ℝ, v ≠ 0 ∧ Matrix.vecMul v (G t) = 0 := by
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hc := hG.matrix_det.continuousOn (s := Icc (0:ℝ) 1)
  have him : (0:ℝ) ∈ (fun t => (G t).det) '' Icc (0:ℝ) 1 := by
    rcases mul_neg_iff.mp ho with h|h
    · exact intermediate_value_Icc' h01 hc ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc h01 hc ⟨h.1.le,h.2.le⟩
  obtain ⟨t,ht,hd⟩ := him
  exact ⟨t,ht,Matrix.exists_vecMul_eq_zero_iff.mpr hd⟩

#print axioms projected_singularity
#print axioms crossing
#print axioms optimal_visible_line
#print axioms exact_padded_path
end GSD.B06.VisibleFactor
