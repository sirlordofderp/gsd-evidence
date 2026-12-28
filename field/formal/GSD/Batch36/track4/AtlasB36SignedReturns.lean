import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact two-vertex CEX-017. The channel bit is a signed physical carrier and
the output is a calibrated local reading. The only available move swaps sites. -/
namespace GSD36.SignedReturns
noncomputable section
open Set

/-- With mean r, matching and flipping have probabilities (1+r)/2 and (1-r)/2. -/
def kernel (r : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1+r)/2 else (1-r)/2

theorem signed_noise_measure (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 1) :
    (∀ x y, 0 ≤ kernel r x y) ∧
    (∀ x, kernel r x false + kernel r x true = 1) ∧
    (∀ x, kernel r x x - kernel r x (!x) = r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    obtain ⟨hl, hu⟩ := hr
    unfold kernel
    split <;> linarith
  · intro x
    cases x <;> simp [kernel] <;> ring
  · intro x
    cases x <;> simp [kernel] <;> ring

/-- Fresh edges multiply conditional probabilities. Summing over the
intermediate sign gives the kernel with the product of means. -/
theorem independent_composition (a b : ℝ) (x y : Bool) :
    kernel a x false * kernel b false y + kernel a x true * kernel b true y =
      kernel (a*b) x y := by
  cases x <;> cases y <;> simp [kernel] <;> ring

def endpoint (site : Bool) : ℕ → Bool
  | 0 => site
  | n+1 => endpoint (!site) n

def pathGain (a : Bool → ℝ) (site : Bool) : ℕ → ℝ
  | 0 => 1
  | n+1 => a site * pathGain a (!site) n

/-- n edges, beginning at the given site. Conditional on the current sign,
each crossing uses a new draw of the sign multiplier for that edge. -/
def pathKernel (a : Bool → ℝ) (site : Bool) : ℕ → Bool → Bool → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n+1, x, y =>
      kernel (a site) x false * pathKernel a (!site) n false y +
        kernel (a site) x true * pathKernel a (!site) n true y

theorem path_kernel_closed_form (a : Bool → ℝ) (site : Bool) (n : ℕ) (x y : Bool) :
    pathKernel a site n x y = kernel (pathGain a site n) x y := by
  induction n generalizing site x y with
  | zero => cases x <;> cases y <;> norm_num [pathKernel, pathGain, kernel]
  | succ n ih =>
    rw [pathKernel, ih, ih, independent_composition]
    rfl

/-- A well-formed edge family gives well-formed finite path kernels. -/
theorem path_probability (a : Bool → ℝ) (ha : ∀ x, a x ∈ Icc (-1 : ℝ) 1)
    (site : Bool) (n : ℕ) (x : Bool) :
    (∀ y, 0 ≤ pathKernel a site n x y) ∧
      pathKernel a site n x false + pathKernel a site n x true = 1 := by
  induction n generalizing site x with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro y; cases x <;> cases y <;> norm_num [pathKernel]
    · cases x <;> norm_num [pathKernel]
  | succ n ih =>
    obtain ⟨h0, h0norm⟩ := ih (!site) false
    obtain ⟨h1, h1norm⟩ := ih (!site) true
    obtain ⟨hna, hnorm, _⟩ := signed_noise_measure (a site) (ha site)
    constructor
    · intro y; rw [pathKernel]
      exact add_nonneg (mul_nonneg (hna x false) (h0 y)) (mul_nonneg (hna x true) (h1 y))
    · simp only [pathKernel]
      calc
        _ = kernel (a site) x false *
              (pathKernel a (!site) n false false + pathKernel a (!site) n false true) +
              kernel (a site) x true *
              (pathKernel a (!site) n true false + pathKernel a (!site) n true true) := by ring
        _ = 1 := by rw [h0norm, h1norm, mul_one, mul_one, hnorm]

/-- Every conditional difference between agreement and disagreement is the
same, so the fair-start signed comparison also equals this value. -/
theorem path_contrast (a : Bool → ℝ) (site : Bool) (n : ℕ) (x : Bool) :
    pathKernel a site n x x - pathKernel a site n x (!x) = pathGain a site n := by
  rw [path_kernel_closed_form, path_kernel_closed_form]
  cases x <;> simp [kernel] <;> ring

theorem endpoint_parity (site : Bool) (n : ℕ) :
    endpoint site n = if n % 2 = 0 then site else !site := by
  induction n generalizing site with
  | zero => rfl
  | succ n ih =>
    rw [endpoint, ih]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
      cases site <;> rfl

/-- This enumerates all closed walks: the empty walk and any number of
two-edge turns, from both named starting vertices. -/
theorem closed_count (site : Bool) (n : ℕ) :
    endpoint site n = site ↔ ∃ turns : ℕ, n = 2*turns := by
  rw [endpoint_parity]
  constructor
  · intro h
    by_cases hp : n % 2 = 0
    · exact ⟨n/2, by omega⟩
    · rw [if_neg hp] at h
      cases site <;> contradiction
  · rintro ⟨j, rfl⟩
    rw [if_pos (by omega)]

theorem return_gain (a : Bool → ℝ) (site : Bool) (j : ℕ) :
    pathGain a site (2*j) = (a false*a true)^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    cases site <;> simp only [pathGain, Bool.not_false, Bool.not_true, ih, pow_succ] <;> ring

def table (a : ℝ) (site : Bool) : ℝ :=
  if site then 1/(4*a) else a

theorem feasible_family (a : ℝ) (ha : a ∈ Icc (1/4 : ℝ) 1) :
    (∀ site, table a site ∈ Icc (1/4 : ℝ) 1) ∧
      table a false * table a true = 1/4 := by
  obtain ⟨hl, hu⟩ := ha
  have hp : 0 < 4*a := by linarith
  refine ⟨?_, ?_⟩
  · intro site
    cases site
    · exact ⟨hl, hu⟩
    · change (1/4 : ℝ) ≤ 1/(4*a) ∧ 1/(4*a) ≤ 1
      exact ⟨(le_div_iff hp).2 (by linarith), (div_le_iff hp).2 (by linarith)⟩
  · change a * (1/(4*a)) = 1/4
    field_simp
    ring

/-- A fixed marked closed test sees exactly the same conditional kernel in
each member of the family, not only the same contrast after fair averaging. -/
theorem all_marked_closed (a : ℝ) (ha : a ∈ Icc (1/4 : ℝ) 1) (site : Bool)
    (n : ℕ) (hc : endpoint site n = site) :
    ∃ j : ℕ, n = 2*j ∧ pathGain (table a) site n = (1/4 : ℝ)^j ∧
      ∀ x y, pathKernel (table a) site n x y = kernel ((1/4 : ℝ)^j) x y := by
  obtain ⟨j, rfl⟩ := (closed_count site n).1 hc
  have hg : pathGain (table a) site (2*j) = (1/4 : ℝ)^j := by
    rw [return_gain, (feasible_family a ha).2]
  exact ⟨j, rfl, hg, fun x y => by rw [path_kernel_closed_form, hg]⟩

/-- Success of any deterministic decision from the local outgoing sign y,
when the incoming sign is fair. -/
def success (r : ℝ) (decision : Bool → Bool) : ℝ :=
  (kernel r (decision false) false + kernel r (decision true) true) / 2

def best (r : ℝ) : ℝ := (1 + |r|) / 2

theorem optimal_fair_success (r : ℝ) :
    (∀ g : Bool → Bool, success r g ≤ best r) ∧
      ∃ g : Bool → Bool, success r g = best r := by
  by_cases hr : 0 ≤ r
  · rw [best, abs_of_nonneg hr]
    constructor
    · intro g
      cases hg0 : g false <;> cases hg1 : g true <;> simp [success, kernel, hg0, hg1] <;> linarith
    · refine ⟨id, ?_⟩
      simp [success, kernel]
  · have h := le_of_not_ge hr
    rw [best, abs_of_nonpos h]
    constructor
    · intro g
      cases hg0 : g false <;> cases hg1 : g true <;> simp [success, kernel, hg0, hg1] <;> linarith
    · refine ⟨fun x => !x, ?_⟩
      simp [success, kernel]; ring

/-- A randomized reader's two parameters are the chances it reports false
given a false or true readout, respectively. Randomization cannot improve the
fair-input optimum. -/
def randomSuccess (r q0 q1 : ℝ) : ℝ :=
  (q0*kernel r false false + (1-q0)*kernel r true false +
    q1*kernel r false true + (1-q1)*kernel r true true)/2

theorem randomized_upper (r q0 q1 : ℝ)
    (h0 : q0 ∈ Icc (0:ℝ) 1) (h1 : q1 ∈ Icc (0:ℝ) 1) :
    randomSuccess r q0 q1 ≤ best r := by
  have hi : randomSuccess r q0 q1 = (1+(q0-q1)*r)/2 := by simp [randomSuccess, kernel]; ring
  rw [hi, best]
  have hlo : -1 ≤ q0-q1 := by linarith [h0.1, h1.2]
  have hhi : q0-q1 ≤ 1 := by linarith [h0.2, h1.1]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add_left
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hhi hr
  · rw [abs_of_nonpos (le_of_not_ge hr)]
    simpa only [neg_mul, one_mul] using mul_le_mul_of_nonpos_right hlo (le_of_not_ge hr)

theorem two_open_fixtures :
    table 1 false = 1 ∧ table 1 true = 1/4 ∧
    table (1/2) false = 1/2 ∧ table (1/2) true = 1/2 ∧
    best (pathGain (table 1) false 1) = 1 ∧
    best (pathGain (table (1/2)) false 1) = 3/4 := by
  norm_num [table, best, pathGain, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

theorem open_success_interval (s : ℝ) :
    (∃ a ∈ Icc (1/4 : ℝ) 1, best (pathGain (table a) false 1) = s) ↔
      s ∈ Icc (5/8 : ℝ) 1 := by
  have h (a : ℝ) (ha : a ∈ Icc (1/4 : ℝ) 1) :
      best (pathGain (table a) false 1) = (1+a)/2 := by
    have hp : 0 ≤ a := by linarith [ha.1]
    simp [best, pathGain, table, abs_of_nonneg hp]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [h a ha]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · intro hs
    have ha : 2*s-1 ∈ Icc (1/4 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨2*s-1, ha, by rw [h _ ha]; ring⟩

/-- The loss on the nonzero domain is −log |r|. No finite log loss is assigned
to contrast zero: Lean's total real logarithm at zero is not a physical value. -/
def logLoss (r : ℝ) : Option ℝ := if r = 0 then none else some (-Real.log |r|)

theorem zero_contrast_erases :
    (∀ x y, kernel 0 x y = (1/2 : ℝ)) ∧
    (∀ g, success 0 g = (1/2 : ℝ)) ∧ logLoss 0 = none := by
  have h (x y : Bool) : kernel 0 x y = (1/2 : ℝ) := by unfold kernel; split <;> norm_num
  exact ⟨h, fun g => by norm_num [success, h], by simp [logLoss]⟩

theorem zero_loss_iff_unit_contrast (r : ℝ) : logLoss r = some 0 ↔ |r| = 1 := by
  by_cases hr : r = 0
  · simp [hr, logLoss]
  · simp only [logLoss, if_neg hr, Option.some.injEq, neg_eq_zero]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (abs_pos.mpr hr), fun h => h ▸ Real.log_one⟩

end
end GSD36.SignedReturns
