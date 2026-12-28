import Mathlib.Tactic

namespace GSD22.HorizonBox

open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- A row of the nonnegative internal-state block of the dependency walk. -/
def step (A : V → V → ℝ) (x : V → ℝ) (i : V) : ℝ := ∑ j, A i j * x j

/-- Starting from zero, g is the constant forcing due to pinned terminals. -/
def state (A : V → V → ℝ) (g : V → ℝ) (e : ℕ → V → ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | n+1, i => step A (state A g e n) i + g i + e n i

/-- Internal mass left after n transitions, from each initial vertex. -/
def tail (A : V → V → ℝ) : ℕ → V → ℝ
  | 0, _ => 1
  | n+1, i => step A (tail A n) i

/-- Truncated visit count before terminal absorption, in recurrence form. -/
def visits (A : V → V → ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | n+1, i => step A (visits A n) i + 1

def radius (A : V → V → ℝ) (M d : ℝ) (n : ℕ) (i : V) : ℝ :=
  M * tail A n i + d * visits A n i

theorem radius_succ (A : V → V → ℝ) (M d : ℝ) (n : ℕ) (i : V) :
    radius A M d (n+1) i = step A (radius A M d n) i + d := by
  simp only [radius, tail, visits, step, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_left_comm, mul_one]
  abel

/-- Componentwise bound for every admissible pinned harmonic target and offset sequence.
This is deterministic; no independence assumption is used. -/
theorem finite_bound (A : V → V → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (g s : V → ℝ) (hs : ∀ i, s i = step A s i + g i)
    (e : ℕ → V → ℝ) (M d : ℝ) (hM : ∀ i, |s i| ≤ M)
    (hd : ∀ n i, |e n i| ≤ d) (n : ℕ) (i : V) :
    |state A g e n i - s i| ≤ radius A M d n i := by
  induction n generalizing i with
  | zero => simpa [state, radius, tail, visits] using hM i
  | succ n ih =>
    have hstep : state A g e (n+1) i - s i =
        (∑ j, A i j * (state A g e n j - s j)) + e n i := by
      simp only [state, step, mul_sub, Finset.sum_sub_distrib]
      have h := hs i
      unfold step at h
      linarith
    rw [hstep, radius_succ]
    calc
      _ ≤ |∑ j, A i j * (state A g e n j - s j)| + |e n i| := abs_add _ _
      _ ≤ (∑ j, |A i j * (state A g e n j - s j)|) + d :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (hd n i)
      _ ≤ _ := by
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hA i j)]
        exact mul_le_mul_of_nonneg_left (ih j) (hA i j)

/-- All terminals read -M, so their contribution is -M times the missing
row mass. Disturbances +d at every node and tick attain the radius exactly. -/
theorem finite_attains (A : V → V → ℝ) (M d : ℝ) (n : ℕ) (i : V) :
    state A (fun k => -M * (1 - ∑ j, A k j)) (fun _ _ => d) n i - (-M) =
      radius A M d n i := by
  induction n generalizing i with
  | zero => simp [state, radius, tail, visits]
  | succ n ih =>
    have h : ∀ j, state A (fun k => -M * (1 - ∑ l, A k l)) (fun _ _ => d) n j =
        radius A M d n j - M := by intro j; linarith [ih j]
    rw [radius_succ]
    rw [state]
    simp only [step, h]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

/-- The visit recurrence is exactly the sum of survival masses from depth
0 up to, but not including, the horizon. -/
theorem visits_as_tail_sum (A : V → V → ℝ) (n : ℕ) (i : V) :
    visits A n i = ∑ k ∈ Finset.range n, tail A k i := by
  induction n generalizing i with
  | zero => simp [visits]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [visits, step, ih, Finset.mul_sum, tail]
    rw [Finset.sum_comm]

/-- The extremal forcing comes from one legal vector of terminal values, even
if distinct internal nodes read the same terminal. Both harmonicity and
attainment in absolute error are explicit. -/
theorem constant_terminal_witness {S : Type*} [Fintype S]
    (A : V → V → ℝ) (B : V → S → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (rows : ∀ i, (∑ j, A i j) + ∑ t, B i t = 1)
    (M d : ℝ) (hM : 0 ≤ M) (hd : 0 ≤ d) (n : ℕ) (i : V) :
    (∀ k, -M = step A (fun _ => -M) k + ∑ t, B k t * (-M)) ∧
    |state A (fun k => ∑ t, B k t * (-M)) (fun _ _ => d) n i - (-M)| =
      radius A M d n i := by
  have split : ∀ k, ∑ t, B k t * (-M) = -M * (1 - ∑ j, A k j) := by
    intro k
    rw [← Finset.sum_mul]
    have h : ∑ t, B k t = 1 - ∑ j, A k j := by linarith [rows k]
    rw [h, mul_comm]
  have hs : ∀ k, -M = step A (fun _ => -M) k + ∑ t, B k t * (-M) := by
    intro k
    rw [split, step, ← Finset.sum_mul]
    ring
  refine ⟨hs, ?_⟩
  have upper := finite_bound A hA (fun k => ∑ t, B k t * (-M)) (fun _ => -M)
    hs (fun _ _ => d) M d (fun _ => by simp [abs_of_nonneg hM])
    (fun _ _ => by simp [abs_of_nonneg hd]) n i
  have hr : 0 ≤ radius A M d n i := le_trans (abs_nonneg _) upper
  simp_rw [split]
  rw [finite_attains, abs_of_nonneg hr]

end GSD22.HorizonBox
