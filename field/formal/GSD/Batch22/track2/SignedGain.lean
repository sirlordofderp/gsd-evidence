import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed

namespace GSD22.SignedGain

open Filter
open scoped Topology

/-- Perturbation dynamics about the nominal signal for coefficient -1/2. -/
noncomputable def err (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => -(1/2 : ℝ) * err e n + e n

noncomputable def peak (n : ℕ) : ℝ := 2 * (1 - (1/2 : ℝ)^n)

theorem peak_rec (n : ℕ) : peak (n+1) = (1/2 : ℝ) * peak n + 1 := by
  unfold peak
  rw [pow_succ]
  ring

theorem bounded_gain (e : ℕ → ℝ) (he : ∀ k, |e k| ≤ 1) (n : ℕ) :
    |err e n| ≤ peak n := by
  induction n with
  | zero => norm_num [err, peak]
  | succ n ih =>
    rw [err, peak_rec]
    calc
      _ ≤ |-(1/2 : ℝ) * err e n| + |e n| := abs_add _ _
      _ ≤ _ := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        linarith [he n]

/-- A single admissible alternating input attains the bound at every horizon. -/
theorem alternating_attains (n : ℕ) :
    (∀ k : ℕ, |(-1 : ℝ)^(k+1)| ≤ 1) ∧
    |err (fun k => (-1 : ℝ)^(k+1)) n| = peak n := by
  have hal : ∀ k : ℕ, err (fun j => (-1 : ℝ)^(j+1)) k = (-1 : ℝ)^k * peak k := by
    intro k
    induction k with
    | zero => norm_num [err, peak]
    | succ k ih => rw [err, ih, peak_rec, pow_succ]; ring
  constructor
  · intro k; simp [abs_pow]
  · rw [hal, abs_mul, abs_pow]
    have h : 0 ≤ peak n := le_trans (abs_nonneg _) (bounded_gain (fun _ => 0) (by simp) n)
    simp [abs_of_nonneg h]

theorem constant_response (n : ℕ) :
    err (fun _ => 1) n = (2/3 : ℝ) * (1 - (-(1/2 : ℝ))^n) := by
  induction n with
  | zero => norm_num [err]
  | succ n ih => rw [err, ih, pow_succ]; ring

/-- The asymptotic worst-case gain is two, whereas unit constant forcing has
gain two thirds. In the nominal unperturbed recursion the coefficient on a
constant input x is 3/2, so the stationary transfer x ↦ x is the identity. -/
theorem gain_limits :
    Tendsto peak atTop (𝓝 2) ∧ Tendsto (err (fun _ => 1)) atTop (𝓝 (2/3 : ℝ)) ∧
    ∀ x : ℝ, -(1/2 : ℝ) * x + (3/2 : ℝ) * x = x := by
  have h₁ := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1/2 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := -(1/2 : ℝ)) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
  constructor
  · change Tendsto (fun n : ℕ => 2 * (1 - (1/2 : ℝ)^n)) atTop (𝓝 2)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h₁)
  constructor
  · have eq : err (fun _ => 1) = (fun n : ℕ => (2/3 : ℝ) * (1 - (-(1/2 : ℝ))^n)) := funext constant_response
    rw [eq]
    simpa using (tendsto_const_nhds (x := (2/3 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h₂)
  · intro x; ring

end GSD22.SignedGain
