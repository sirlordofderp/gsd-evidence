import Mathlib.Tactic

namespace GSD.B17.SecondOnlyDiffusion

noncomputable def drift (x : ℝ) : ℝ := -x / (1+x^2)
noncomputable def variance (x : ℝ) : ℝ := 1 + 2*x^2 / (1+x^2)
noncomputable def secondGen (x : ℝ) : ℝ := 2*x*drift x + variance x
noncomputable def firstLaw (f : ℝ → ℝ) : ℝ := f 1
noncomputable def secondLaw (f : ℝ → ℝ) : ℝ := (f 0 + f (Real.sqrt 2)) / 2

theorem lawful_variance (x : ℝ) : 0 < variance x := by
  unfold variance
  positivity

theorem second_cancels (x : ℝ) : secondGen x = 1 := by
  unfold secondGen drift variance
  field_simp [show (1+x^2) ≠ 0 by positivity]
  ring

theorem equal_second_records :
    firstLaw (fun x => x^2) = secondLaw (fun x => x^2) ∧
    firstLaw secondGen = secondLaw secondGen := by
  unfold firstLaw secondLaw
  simp [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), second_cancels]

theorem unequal_first_changes : firstLaw drift ≠ secondLaw drift := by
  unfold firstLaw secondLaw drift
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  norm_num
  intro h
  nlinarith

end GSD.B17.SecondOnlyDiffusion
