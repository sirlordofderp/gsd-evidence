import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace GSD7.Compression
open Matrix
open scoped Matrix
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (F : Matrix I J ℝ) (P : Matrix I I ℝ)

private theorem proj_idem (hi : Fᴴ * F = 1) :
   (1 - F * Fᴴ) * (1 - F * Fᴴ) = 1 - F * Fᴴ := by
  have sq : F * Fᴴ * (F * Fᴴ) = F * Fᴴ := by
    calc F * Fᴴ * (F * Fᴴ) = F * (Fᴴ * F) * Fᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hi,Matrix.mul_one]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,sq, sub_self, sub_zero]

theorem defect_gram (hi : Fᴴ * F = 1) (hr : Pᴴ = P) :
    Fᴴ * (P * P) * F - (Fᴴ * P * F) * (Fᴴ * P * F) =
    ((1-F*Fᴴ)*(P*F))ᴴ * ((1-F*Fᴴ)*(P*F)) := by
  have simpQ : (1-F*Fᴴ)ᴴ = 1-F*Fᴴ := by simp
  calc
   _ = (Fᴴ*P)*((1-F*Fᴴ)*(P*F)) := by
     simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
   _ = (Fᴴ*P)*(((1-F*Fᴴ)*(1-F*Fᴴ))*(P*F)) := by rw [proj_idem F hi]
   _ = _ := by simp only [Matrix.conjTranspose_mul, simpQ, hr, Matrix.mul_assoc]

theorem zero_iff_invariant (hi : Fᴴ * F = 1) (hr : Pᴴ = P) :
    Fᴴ * (P * P) * F - (Fᴴ * P * F) * (Fᴴ * P * F) = 0 ↔
    P*F = F*(Fᴴ*(P*F)) := by
  rw [defect_gram F P hi hr,Matrix.conjTranspose_mul_self_eq_zero, Matrix.sub_mul,
      Matrix.one_mul,sub_eq_zero,Matrix.mul_assoc]

end GSD7.Compression
