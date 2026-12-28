import Mathlib.Tactic
namespace GSD11.StationaryCompass
abbrev V := Fin 3 → ℝ
abbrev K := Fin 3 → V
def dot (a b : V) := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
def step (k : K) (v : V) : V := fun i => dot (k i) v
def tr (k : K) := k 0 0 + k 1 1 + k 2 2
def minor (k : K) := k 0 0 * k 1 1 + k 1 1 * k 2 2 + k 2 2 * k 0 0 -
  k 0 1 * k 1 0 - k 1 2 * k 2 1 - k 2 0 * k 0 2
def det (k : K) := k 0 0*(k 1 1*k 2 2-k 1 2*k 2 1) -
  k 0 1*(k 1 0*k 2 2-k 1 2*k 2 0) + k 0 2*(k 1 0*k 2 1-k 1 1*k 2 0)
theorem recurrence (k : K) (a v : V) :
    dot a (step k (step k (step k v))) =
    tr k * dot a (step k (step k v)) - minor k * dot a (step k v) + det k * dot a v := by
  unfold step dot tr minor det
  ring
theorem minor_bound (k : K) (h : ∀ i j, 0 ≤ k i j) : 3 * minor k ≤ (tr k)^2 := by
  unfold minor tr
  nlinarith [sq_nonneg (k 0 0 - k 1 1), sq_nonneg (k 1 1 - k 2 2),
    sq_nonneg (k 2 2 - k 0 0), mul_nonneg (h 0 1) (h 1 0),
    mul_nonneg (h 1 2) (h 2 1), mul_nonneg (h 2 0) (h 0 2)]
/-- No nonnegative three-state stationary matrix, even without normalization,
matches the six prescribed outputs. Values are eight times event probabilities. -/
theorem no_three_state (k : K) (hk : ∀ i j, 0 ≤ k i j) (a : V) (v : ℕ → V)
    (hstep : ∀ n, v (n+1) = step k (v n))
    (y0 : dot a (v 0) = 5) (y1 : dot a (v 1) = 4)
    (y2 : dot a (v 2) = 3) (y3 : dot a (v 3) = 4)
    (y4 : dot a (v 4) = 5) (y5 : dot a (v 5) = 4) : False := by
  have r (n : ℕ) : dot a (v (n+3)) = tr k * dot a (v (n+2)) -
      minor k * dot a (v (n+1)) + det k * dot a (v n) := by
    rw [hstep (n+2), hstep (n+1), hstep n]
    exact recurrence k a (v n)
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  norm_num at r0 r1 r2
  rw [y3,y2,y1,y0] at r0
  rw [y4,y3,y2,y1] at r1
  rw [y5,y4,y3,y2] at r2
  have t : tr k = 1 := by linarith
  have m : minor k = 1 := by linarith
  have h := minor_bound k hk
  rw [t,m] at h
  norm_num at h
end GSD11.StationaryCompass
