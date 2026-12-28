import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
/-! C10/G6: identical complete marginal observations and predictors need not
give identical initial ReLU training derivatives. All derivatives are of genuine
real functions. No positive-time ODE existence or uniqueness is assumed proved. -/
namespace GSD.B05.Omega50.ReLU
open Filter Topology
noncomputable def law (u v : ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  (g u 1 + g (-u) 1 + g v (-1) + g (-v) (-1))/4

theorem marginal_indistinguishable (u v : ℝ) (g h : ℝ → ℝ) :
    law u v (fun a _ => g a) = law v u (fun a _ => g a) ∧
    law u v (fun _ w => h w) = law v u (fun _ w => h w) := by
  dsimp [law]; constructor <;> ring

theorem all_predictions_zero (u v x : ℝ) :
    law u v (fun a w => a * max (w*x) 0) = 0 ∧ law u v (fun a w => a*w) = 0 := by
  dsimp [law]; constructor <;> ring

theorem unit_training_derivative (a w : ℝ → ℝ) (a₀ w₀ : ℝ) (hw : w 0 = w₀)
    (ha : a 0 = a₀) (hn : w₀ ≠ 0)
    (da : HasDerivAt a (max w₀ 0) 0)
    (dw : HasDerivAt w (if 0 < w₀ then a₀ else 0) 0) :
    HasDerivAt (fun t => a t * max (w t) 0)
      (if 0 < w₀ then w₀^2+a₀^2 else 0) 0 := by
  by_cases h : 0 < w₀
  · have de := da.mul dw
    rw [max_eq_left h.le, if_pos h, hw, ha] at de
    rw [if_pos h]
    have de' : HasDerivAt (fun t => a t * w t) (w₀^2+a₀^2) 0 := by
      convert de using 1; ring
    apply de'.congr_of_eventuallyEq
    filter_upwards [dw.continuousAt.eventually (lt_mem_nhds (show 0 < w 0 by simpa only [hw] using h))] with t ht
    simp [max_eq_left (le_of_lt ht)]
  · have hn' : w 0 < 0 := hw ▸ lt_of_le_of_ne (le_of_not_gt h) hn
    rw [if_neg h]
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [dw.continuousAt.eventually (gt_mem_nhds hn')] with t ht
    simp [max_eq_right (le_of_lt ht)]

theorem four_atom_slope (u v : ℝ) (a w : ℝ → ℝ → ℝ → ℝ)
    (ha : ∀ c s, a c s 0 = c) (hw : ∀ c s, w c s 0 = s)
    (da : ∀ c s, HasDerivAt (a c s) (max s 0) 0)
    (dw : ∀ c s, HasDerivAt (w c s) (if 0 < s then c else 0) 0) :
    HasDerivAt (fun t => law u v (fun c s => a c s t * max (w c s t) 0))
      ((1+u^2)/2) 0 := by
  have aux := fun c s (hn : s ≠ 0) =>
    unit_training_derivative (a c s) (w c s) c s (hw c s) (ha c s) hn (da c s) (dw c s)
  have h := ((((aux u 1 one_ne_zero).add (aux (-u) 1 one_ne_zero)).add
    (aux v (-1) (by norm_num))).add (aux (-v) (-1) (by norm_num))).div_const 4
  convert h using 1
  norm_num; ring

/-- An explicit differentiable realization of the prescribed initial velocities.
These affine tangent paths need not solve the training ODE at positive time. -/
theorem explicit_initial_jet (u v : ℝ) :
    HasDerivAt (fun t => law u v (fun c s => (c+max s 0*t) *
      max (s+(if 0 < s then c else 0)*t) 0)) ((1+u^2)/2) 0 := by
  apply four_atom_slope u v (fun c s t => c + max s 0*t)
    (fun c s t => s + (if 0 < s then c else 0)*t) <;> intro c s
  · simp
  · simp
  · simpa using (((hasDerivAt_id (0:ℝ)).const_mul (max s 0)).const_add c)
  · simpa using (((hasDerivAt_id (0:ℝ)).const_mul (if 0 < s then c else 0)).const_add s)

theorem counterexample_slopes : (((1+(2:ℝ)^2)/2), ((1+(1:ℝ)^2)/2)) = (5/2,1) ∧
    (5/2 : ℝ) ≠ 1 := by norm_num
end GSD.B05.Omega50.ReLU
#print axioms GSD.B05.Omega50.ReLU.marginal_indistinguishable
#print axioms GSD.B05.Omega50.ReLU.all_predictions_zero
#print axioms GSD.B05.Omega50.ReLU.unit_training_derivative
#print axioms GSD.B05.Omega50.ReLU.four_atom_slope
#print axioms GSD.B05.Omega50.ReLU.counterexample_slopes
#print axioms GSD.B05.Omega50.ReLU.explicit_initial_jet
