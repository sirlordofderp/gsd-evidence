import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

/-! C02/G4: finite-dimensional second-moment factors under a shared linear update.
    C41/G1 correction to C01/G1: the Euler congruence is not forward Euler on moments.
    No probability law, ODE solver, or assumptions about the cost of finding a factor. -/
namespace GSD.Omega50.Covariance
open Matrix
variable {n r : Type} [Fintype n] [DecidableEq n] [Fintype r]

theorem update_gram (A : Matrix n n ℝ) (F : Matrix n r ℝ) :
    (A * F) * (A * F)ᵀ = A * (F * Fᵀ) * Aᵀ := by
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Every observation policy here is deterministic and sees only the current Gram state
    and time. No invertibility or full-rank hypothesis. -/
theorem adaptive_history_gram (C : ℕ → Matrix n n ℝ) (F : ℕ → Matrix n r ℝ)
    (policy : ℕ → Matrix n n ℝ → Matrix n n ℝ)
    (h0 : C 0 = F 0 * (F 0)ᵀ)
    (hc : ∀ t, C (t+1) = policy t (C t) * C t * (policy t (C t))ᵀ)
    (hf : ∀ t, F (t+1) = policy t (F t * (F t)ᵀ) * F t) :
    ∀ t, C t = F t * (F t)ᵀ := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [hc t, hf t, ih, update_gram]

/-- For a particle step (I+K), where K includes the step size, the final summand
    is the generally nonzero quadratic correction. No symmetry assumed. -/
theorem euler_second_order (K S : Matrix n n ℝ) :
    (1+K) * S * (1+K)ᵀ = S + K*S + S*Kᵀ + K*S*Kᵀ := by
  rw [Matrix.transpose_add, Matrix.transpose_one]
  noncomm_ring

end GSD.Omega50.Covariance
#print axioms GSD.Omega50.Covariance.update_gram
#print axioms GSD.Omega50.Covariance.adaptive_history_gram
#print axioms GSD.Omega50.Covariance.euler_second_order
