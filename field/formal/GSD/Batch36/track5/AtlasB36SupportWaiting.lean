import WaitingGate
import Mathlib.Probability.Distributions.Geometric

/-! CEX-019: Bernoulli word support, geometric first hits, and transient visits.
The finite trial law is the independent product; the transient variant changes
only what happens after the first hit. -/
namespace GSD36.SupportWaiting
open Filter
open scoped Topology
open GSD23.WaitingGate

noncomputable def letter (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

noncomputable def cylinder (p : ℝ) : List Bool → ℝ
  | [] => 1
  | b :: w => letter p b * cylinder p w

noncomputable def expectation (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => letter p true * expectation p n (fun w => F (true :: w)) +
              letter p false * expectation p n (fun w => F (false :: w))

theorem normalized_trials (p : ℝ) (n : ℕ) (c : ℝ) :
    expectation p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change p * expectation p n (fun _ => c) + (1-p) * expectation p n (fun _ => c) = c
    rw [ih]
    ring

theorem word_atom (p : ℝ) (w : List Bool) :
    expectation p w.length (fun v => if v = w then 1 else 0) = cylinder p w := by
  induction w with
  | nil => simp [expectation, cylinder]
  | cons b w ih =>
    cases b <;> simp [expectation, cylinder, ih, normalized_trials]

theorem full_finite_support {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (w : List Bool) :
    0 < cylinder p w := by
  induction w with
  | nil => simp [cylinder]
  | cons b w ih =>
    refine mul_pos ?_ ih
    cases b
    · exact sub_pos.mpr h1
    · exact h0

noncomputable def weightedTrue (u v : ℝ) : ℝ := u / (u+v)

theorem weighting_not_identified :
    weightedTrue 1 1 = 1/2 ∧ weightedTrue 2 1 = 2/3 ∧
    (∀ w, 0 < cylinder (weightedTrue 1 1) w ∧ 0 < cylinder (weightedTrue 2 1) w) ∧
    cylinder (weightedTrue 1 1) [true] ≠ cylinder (weightedTrue 2 1) [true] := by
  have h₁ : weightedTrue 1 1 = 1/2 := by norm_num [weightedTrue]
  have h₂ : weightedTrue 2 1 = 2/3 := by norm_num [weightedTrue]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · intro w
    rw [h₁,h₂]
    exact ⟨full_finite_support (by norm_num) (by norm_num) w,
      full_finite_support (by norm_num) (by norm_num) w⟩
  · rw [h₁,h₂]
    norm_num [cylinder, letter]

inductive Phase
  | waiting | target | gone
  deriving DecidableEq

def step (sticky : Bool) (flip : Bool) : Phase → Phase
  | .waiting => if flip then .target else .waiting
  | .target => if sticky then .target else .gone
  | .gone => .gone

def follow (sticky : Bool) : List Bool → Phase → Phase
  | [], s => s
  | b :: w, s => follow sticky w (step sticky b s)

theorem absorbing (w : List Bool) : follow true w .target = .target := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem gone_stays_gone (sticky : Bool) (w : List Bool) :
    follow sticky w .gone = .gone := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem visited_target_iff (sticky : Bool) (w : List Bool) :
    follow sticky w .waiting ≠ .waiting ↔ true ∈ w := by
  have ht (w : List Bool) : follow sticky w .target ≠ .waiting := by
    cases sticky
    · cases w with
      | nil => decide
      | cons b w =>
        change follow false w .gone ≠ .waiting
        rw [gone_stays_gone]; decide
    · rw [absorbing]; decide
  induction w with
  | nil => simp [follow]
  | cons b w ih =>
    cases b
    · simpa [follow, step] using ih
    · simpa [follow, step] using ht w

theorem absorbing_target_iff (w : List Bool) :
    follow true w .waiting = .target ↔ true ∈ w := by
  induction w with
  | nil => simp [follow]
  | cons b w ih =>
    cases b
    · simpa [follow,step] using ih
    · simp [follow,step,absorbing]

theorem first_hit_cumulative (p : ℝ) (n : ℕ) :
    expectation p n (fun w => if true ∈ w then 1 else 0) = exited (1-p) n := by
  induction n with
  | zero => simp [expectation, exited]
  | succ n ih =>
    have ht : (fun w : List Bool => if true ∈ true :: w then (1:ℝ) else 0) = fun _ => 1 := by
      funext w; simp
    have hf : (fun w : List Bool => if true ∈ false :: w then (1:ℝ) else 0) =
        fun w => if true ∈ w then 1 else 0 := by
      funext w; simp
    change p * expectation p n _ + (1-p) * expectation p n _ =
      (1-(1-p)) + (1-p) * exited (1-p) n
    rw [ht,hf,normalized_trials,ih]
    ring

/-- Failure through H is the complement of the first-hit cumulative mass.
The sticky run's final occupancy equals first entry, unlike the leaky run. -/
theorem failure_through {p : ℝ} (h0 : 0 < p) (sticky : Bool) (H : ℕ) :
    1 - expectation p H (fun w => if follow sticky w .waiting ≠ .waiting then 1 else 0)
      = (1-p)^H := by
  simp only [visited_target_iff, first_hit_cumulative,
    (exact_finite_gate (1-p) (by linarith) H).1, sub_sub_cancel]

/-- The same finite-horizon formula needs only the constant conditional
hazard recurrence, not independence of latent trials. At zero survival the
recurrence still makes sense, without a conditional probability on a null event. -/
theorem hazard_fixes_survival (p : ℝ) (S : ℕ → ℝ)
    (h0 : S 0 = 1) (hstep : ∀ H, S (H+1) = S H * (1-p)) (H : ℕ) :
    S H = (1-p)^H := by
  induction H with
  | zero => simpa using h0
  | succ H ih => rw [hstep, ih, pow_succ]

theorem eventual_entry {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (sticky : Bool) :
    Tendsto (fun H => expectation p H
      (fun w => if follow sticky w .waiting ≠ .waiting then 1 else 0)) atTop (𝓝 1) := by
  have h := (exit_mass_and_delay (1-p) 1 (by linarith) (by linarith)).1
  simpa only [one_mul, visited_target_iff, first_hit_cumulative] using h

/-- In the corresponding countable probability law, time n denotes n failures
followed by the first hit; the total mass of all finite first hits is one. -/
theorem finite_first_hits_mass_one {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) :
    HasSum (fun n : ℕ => cylinder p (List.replicate n false ++ [true])) 1 := by
  have hc (n : ℕ) : cylinder p (List.replicate n false ++ [true]) = (1-p)^n * p := by
    induction n with
    | zero => simp [cylinder, letter]
    | succ n ih =>
      rw [List.replicate_succ]
      change (1-p)*cylinder p (List.replicate n false ++ [true]) = (1-p)^(n+1)*p
      rw [ih,pow_succ]
      ring
  simp_rw [hc]
  exact ProbabilityTheory.geometricPMFRealSum h0 h1

theorem no_uniform_deadline (H : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ sticky : Bool, expectation p H
      (fun w => if follow sticky w .waiting ≠ .waiting then 1 else 0) < 1/2 := by
  let p : ℝ := 1 / (4 * ((H : ℝ)+1))
  have hD : (0:ℝ) < 4 * ((H:ℝ)+1) := by linarith
  have hp : 0 < p := div_pos (by norm_num) hD
  have hq : p < 1 := (div_lt_iff hD).mpr (by linarith)
  have bound (n : ℕ) : exited (1-p) n ≤ (n:ℝ)*p := by
    induction n with
    | zero => simp [exited]
    | succ n ih =>
      rw [exited, Nat.cast_succ]
      have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-p by linarith)
      have hb : (1-p)*((n:ℝ)*p) ≤ (n:ℝ)*p := by
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
        exact mul_le_of_le_one_left (mul_nonneg hn hp.le) (by linarith)
      linarith
  have small : (H:ℝ)*p < 1/2 := by
    change (H:ℝ)*(1 / (4*((H:ℝ)+1))) < 1/2
    rw [← mul_div_assoc]
    apply (div_lt_iff hD).2
    linarith
  refine ⟨p, hp, hq, fun sticky => ?_⟩
  simpa only [visited_target_iff, first_hit_cumulative] using (bound H).trans_lt small

/-- Transient entry: at the next trial the process exits, and never returns.
The statement holds for every following suffix and hence does not rely on its law. -/
theorem entry_without_persistence (b : Bool) (w : List Bool) :
    follow false [true] .waiting = .target ∧
    follow false (b :: w) .target = .gone ∧
    follow false (true :: b :: w) .waiting = .gone := by
  exact ⟨rfl, gone_stays_gone false w, gone_stays_gone false w⟩

end GSD36.SupportWaiting
