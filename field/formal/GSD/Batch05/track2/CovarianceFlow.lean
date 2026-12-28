import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Continuous, entrywise derivative of a finite Gram factor, not a time step. -/
namespace GSD.B05.Omega50.Flow
open Matrix
variable {n r : Type} [Fintype n] [Fintype r]

theorem gram_derivative (B : ℝ → Matrix n r ℝ) (V : Matrix n r ℝ) (t : ℝ)
    (h : ∀ i a, HasDerivAt (fun s => B s i a) (V i a) t) (i j : n) :
    HasDerivAt (fun s => (B s * (B s)ᵀ) i j)
      ((V * (B t)ᵀ + B t * Vᵀ) i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
    using (HasDerivAt.sum (u := Finset.univ) (fun a _ => (h i a).mul (h j a)))

theorem closed_covariance_derivative (B : ℝ → Matrix n r ℝ) (H : Matrix n n ℝ) (t : ℝ)
    (symm : Hᵀ = H) (h : ∀ i a,
      HasDerivAt (fun s => B s i a) (((-2:ℝ) • (H * B t)) i a) t) (i j : n) :
    HasDerivAt (fun s => (B s * (B s)ᵀ) i j)
      (((-2:ℝ) • (H * (B t * (B t)ᵀ) + (B t * (B t)ᵀ) * H)) i j) t := by
  convert gram_derivative B ((-2:ℝ) • (H * B t)) t h i j using 1
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, symm, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, smul_add]
end GSD.B05.Omega50.Flow
#print axioms GSD.B05.Omega50.Flow.gram_derivative
#print axioms GSD.B05.Omega50.Flow.closed_covariance_derivative
