import Mathlib.Tactic

/-! CEX-018: a finite-history classroom model separates a binary
parameter posterior from prediction of the next observable. -/
namespace GSD36.PredictiveState
noncomputable section

def step (a b : Bool) : ℝ := if a = b then 3 / 4 else 1 / 4

def trail (a : Bool) : List Bool → ℝ
  | [] => 1
  | b :: w => step a b * trail b w

def history : List Bool → ℝ
  | [] => 1
  | a :: w => (1 / 2) * trail a w

private theorem row_total (a : Bool) : step a false + step a true = 1 := by
  cases a <;> norm_num [step]

private theorem col_total (a : Bool) : step false a + step true a = 1 := by
  cases a <;> norm_num [step]

private theorem trail_pos (a : Bool) (w : List Bool) : 0 < trail a w := by
  induction w generalizing a with
  | nil => norm_num [trail]
  | cons b w ih =>
    exact mul_pos (by unfold step; split <;> norm_num) (ih b)

private theorem trail_extend (a : Bool) (w : List Bool) (b : Bool) :
    trail a (w ++ [b]) = trail a w * step (w.getLastD a) b := by
  induction w generalizing a with
  | nil => simp [trail, List.getLastD]
  | cons c w ih =>
    have h : (c :: w).getLastD a = w.getLastD c := by
      cases w <;> rfl
    rw [h]
    change step a c * trail c (w ++ [b]) = (step a c * trail c w) * step (w.getLastD c) b
    rw [ih c, mul_assoc]

/-- Exact transition weights, including the specified flip probability. -/
theorem transitions (a : Bool) :
    step a (!a) = 1/4 ∧ step a a = 3/4 ∧ step a false + step a true = 1 := by
  cases a <;> norm_num [step]

/-- All finite observed words have positive cylinder mass, including the empty word. -/
theorem history_positive (w : List Bool) : 0 < history w := by
  cases w with
  | nil => norm_num [history]
  | cons a w => exact mul_pos (by norm_num) (trail_pos a w)

/-- The empty history has mass one and its two single-coordinate extensions
are equally likely. The two right-extensions of any history sum to its mass. -/
theorem fair_process :
    history [] = 1 ∧ history [false] = 1/2 ∧ history [true] = 1/2 ∧
      ∀ w, history (w ++ [false]) + history (w ++ [true]) = history w := by
  refine ⟨rfl, by norm_num [history, trail], by norm_num [history, trail], ?_⟩
  intro w
  cases w with
  | nil => norm_num [history, trail]
  | cons a w =>
    simp only [List.cons_append, history, trail_extend]
    rw [← mul_assoc, ← mul_assoc, ← mul_add, row_total, mul_one]

/-- Left-marginalizing the first observation gives the same law on every
finite word: stationarity, not just equal marginals at the first two times. -/
theorem stationary_history (w : List Bool) :
    history (false :: w) + history (true :: w) = history w := by
  cases w with
  | nil => norm_num [history, trail]
  | cons a w =>
    simp only [history, trail]
    calc
      _ = (1/2 : ℝ) * ((step false a + step true a) * trail a w) := by ring
      _ = _ := by rw [col_total, one_mul]

def weight (t : ℝ) (b : Bool) : ℝ := if b then t else 1-t

def joint (t : ℝ) (b : Bool) (w : List Bool) : ℝ := weight t b * history w

def observed (t : ℝ) (w : List Bool) : ℝ := joint t false w + joint t true w

def posterior (t : ℝ) (w : List Bool) (b : Bool) : ℝ :=
  joint t b w / observed t w

def nextProbability (t : ℝ) (w : List Bool) (b : Bool) : ℝ :=
  observed t (w ++ [b]) / observed t w

/-- Every t in [0,1] gives a genuine binary parameter prior. Joint mass
factorizes by construction with exactly that prior. -/
theorem independent_joint (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ b, 0 ≤ weight t b) ∧ weight t false + weight t true = 1 ∧
    (∀ b, joint t b [] = weight t b) ∧
    (∀ b w, joint t b w = weight t b * history w) := by
  refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
  · intro b; cases b <;> simp [weight, ht0, sub_nonneg.mpr ht1]
  · simp [weight]
  · intro b; simp [joint, history]

/-- Varying the independent prior leaves the law of every finite observed
word unchanged. The identity is algebraic; independent_joint gives the
interval in which these masses are probabilities. -/
theorem observed_prior_free (t : ℝ) (w : List Bool) :
    observed t w = history w := by
  simp only [observed, joint, weight, Bool.false_eq_true, Bool.true_eq, if_false, if_true]
  ring

/-- The full parameter posterior is constant across histories, and fair
when the prior is fair. Every denominator is positive. -/
theorem posterior_is_prior (t : ℝ) (w : List Bool) :
    posterior t w = weight t ∧ posterior (1/2) w = fun _ => 1/2 := by
  have h (p : ℝ) (b : Bool) : posterior p w b = weight p b := by
    unfold posterior joint
    rw [observed_prior_free, mul_div_assoc, div_self (ne_of_gt (history_positive w)), mul_one]
  refine ⟨funext (h t), funext (fun b => ?_)⟩
  rw [h]
  cases b <;> norm_num [weight]

/-- Two concrete different priors give identical observation cylinder laws
but genuinely different parameter posteriors. -/
theorem distinct_priors_same_observed :
    (∀ w, observed (1/4) w = observed (3/4) w) ∧
    (∀ w, posterior (1/4) w ≠ posterior (3/4) w) := by
  refine ⟨fun w => (observed_prior_free _ w).trans (observed_prior_free _ w).symm, ?_⟩
  intro w h
  have h' := congrFun h true
  rw [(posterior_is_prior (1/4) w).1, (posterior_is_prior (3/4) w).1] at h'
  norm_num [weight] at h'

/-- For every nonempty history and either next observation, the last
observation is enough for the exact conditional prediction. -/
theorem next_observation (t : ℝ) (a : Bool) (w : List Bool) (b : Bool) :
    nextProbability t (a :: w) b = step (w.getLastD a) b := by
  unfold nextProbability
  simp only [observed_prior_free, List.cons_append, history, trail_extend]
  have hn : (1/2 : ℝ) * trail a w ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) (trail_pos a w))
  rw [← mul_assoc, mul_comm ((1 / 2) * trail a w), mul_div_assoc, div_self hn, mul_one]

theorem next_one_last (t : ℝ) (a : Bool) (w : List Bool) :
    nextProbability t (a :: w) true = if w.getLastD a then 3/4 else 1/4 := by
  rw [next_observation]
  cases e : w.getLastD a <;> norm_num [step, e]

/-- Even a predictor receiving the entire exact parameter posterior cannot
produce both next-observation probabilities. -/
theorem posterior_not_predictive :
    ¬ ∃ f : (Bool → ℝ) → ℝ, ∀ w : List Bool,
      w ≠ [] → f (posterior (1/2) w) = nextProbability (1/2) w true := by
  rintro ⟨f, hf⟩
  have h0 := hf [false] (by simp)
  have h1 := hf [true] (by simp)
  rw [(posterior_is_prior (1/2) [false]).2, next_one_last] at h0
  rw [(posterior_is_prior (1/2) [true]).2, next_one_last] at h1
  norm_num [List.getLastD] at h0 h1
  linarith

end
end GSD36.PredictiveState
