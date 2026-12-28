import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! Atlas BRG-052 (line 127). Work in orthonormal coordinates: the adjoint
is conjugate transpose. The algebra works over any involutive star ring;
in particular it applies to rectangular real or complex Hilbert matrices. -/
namespace GSD31.ProjectionDefect
open Matrix
open scoped Matrix

section Algebra
variable {R X Y : Type*} [Ring R] [StarRing R] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]
variable (L : Matrix X Y R) (T : Matrix X X R)

abbrev proj := L * Lᴴ
abbrev comp := Lᴴ * T * L
abbrev escape := (1 - proj L) * (T * L)

/-- A calibrated lift makes the hidden-coordinate complement a Hermitian projection. -/
theorem complement_gram (hL : Lᴴ * L = 1) :
    (1 - proj L)ᴴ * (1 - proj L) = 1 - proj L := by
  have hP : proj L * proj L = proj L := by
    unfold proj
    rw [Matrix.mul_assoc L Lᴴ (L * Lᴴ), ← Matrix.mul_assoc Lᴴ L Lᴴ,
      hL, Matrix.one_mul]
  have hH : (proj L)ᴴ = proj L := by simp [proj]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP, sub_self, sub_zero]

/-- The first term is the compression of T†T, not the compression of T² in general. -/
theorem defect_gram (hL : Lᴴ * L = 1) :
    (escape L T)ᴴ * escape L T =
      Lᴴ * (Tᴴ * T) * L - (comp L T)ᴴ * comp L T := by
  let A := T * L
  let Q := (1 - proj L)
  change (Q * A)ᴴ * (Q * A) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q A,
    show Qᴴ * Q = Q from complement_gram L hL]
  dsimp only [Q, A, proj, comp]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- For self-adjoint T the two-lag term and the ordinary square of B apply. -/
theorem selfadjoint_two_lag (hL : Lᴴ * L = 1) (hT : Tᴴ = T) :
    (escape L T)ᴴ * escape L T =
      Lᴴ * (T * T) * L - comp L T * comp L T := by
  rw [defect_gram L T hL, hT]
  simp only [comp, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hT, Matrix.mul_assoc]

/-- For an isometric T the compressed incident Gramian is the identity. -/
theorem isometry_defect (hL : Lᴴ * L = 1) (hT : Tᴴ * T = 1) :
    (escape L T)ᴴ * escape L T = 1 - (comp L T)ᴴ * comp L T := by
  rw [defect_gram L T hL, hT, Matrix.mul_one, hL]

end Algebra

section Witnesses
/-- false is the first basis coordinate, true the second. -/
def e₁ : Matrix Bool Unit ℝ := fun i _ => if i then 0 else 1
def upper : Matrix Bool Bool ℝ := fun i j => if !i && j then 1 else 0
def lower : Matrix Bool Bool ℝ := fun i j => if i && !j then 2 else 0

/-- The source upper-triangular example: hidden escape vanishes, yet a hidden
input is read back with coefficient one, so observable closure fails. -/
theorem triangular_boundary :
    e₁ᴴ * e₁ = 1 ∧ escape e₁ upper = 0 ∧ e₁ᴴ * upper * (1 - proj e₁) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j; cases i; cases j
    norm_num [e₁, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, Matrix.one_apply]
  · funext i j; cases i <;> cases j <;>
      norm_num [escape, proj, e₁, upper, Matrix.mul_apply, Fintype.sum_bool,
        Matrix.conjTranspose_apply, Matrix.one_apply]
  · intro h
    have bad := congrFun (congrFun h ()) true
    norm_num [proj, e₁, upper, Matrix.mul_apply, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.one_apply] at bad

/-- Switching the nonzero entry to the lower left and scaling it by two:
the actual escaped Gram entry is four, the two-lag shortcut gives zero,
and the isometry shortcut gives one. Calibration remains in force. -/
theorem missing_hypotheses :
    e₁ᴴ * e₁ = 1 ∧
    ((escape e₁ lower)ᴴ * escape e₁ lower) () () = 4 ∧
    (e₁ᴴ * (lower * lower) * e₁ - comp e₁ lower * comp e₁ lower) () () = 0 ∧
    ((1 : Matrix Unit Unit ℝ) - (comp e₁ lower)ᴴ * comp e₁ lower) () () = 1 := by
  refine ⟨triangular_boundary.1, ?_, ?_, ?_⟩ <;>
    norm_num [escape, proj, comp, e₁, lower, Matrix.mul_apply, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.one_apply]

end Witnesses
end GSD31.ProjectionDefect
