import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace GSD08.CommonMetric
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def A : M := !![1,0;0,-1]
noncomputable def B : M := !![1,1;-(1/2),-1]

theorem B_square : B * B = !![1/2,0;0,1/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.mul_apply,Fin.sum_univ_two]

/-- Stronger than failure of common real positive definite Gram matrix:
even positive diagonal entries without symmetry are already impossible. -/
theorem no_positive_diagonal (g : M) (p : 0 < g 0 0) (q : 0 < g 1 1)
    (ha : A.transpose * g = g * A) (hb : B.transpose * g = g * B) : False := by
  have h := congrFun (congrFun ha 0) 1
  have k := congrFun (congrFun hb 0) 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h k
  change (1:ℝ)*g 0 1 + 0*g 1 1 = g 0 0*0 + g 0 1*(-1) at h
  change (1:ℝ)*g 0 1 + (-(1/2))*g 1 1 = g 0 0*1 + g 0 1*(-1) at k
  linarith
end GSD08.CommonMetric
