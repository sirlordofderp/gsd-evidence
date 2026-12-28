import AtlasB31ProjectionDefect
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace Review.Panel
open Matrix GSD31.ProjectionDefect
open scoped Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (L : Matrix X Y ℝ) (A B : Matrix X X ℝ)

theorem cross (h : Lᴴ * L = 1) (hb : Bᴴ = B) :
    (escape L B)ᴴ * escape L A =
    Lᴴ * (B*A) * L - comp L B * comp L A := by
  let Q := 1 - proj L
  change (Q * (B * L))ᴴ * (Q * (A * L)) = _
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Qᴴ Q,
    show Qᴴ * Q = Q from complement_gram L h]
  dsimp only [Q,proj,comp]
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.conjTranspose_mul,
    hb, Matrix.mul_assoc]

theorem hidden_isometry {R : Type} [Fintype R] [DecidableEq R] (F : Matrix X Y ℝ)
    (J : Matrix Y R ℝ) (D E : Matrix R R ℝ)
    (hj : Jᴴ * J = 1) (he : Eᴴ = E)
    (inv : E*D = 1) (inv' : D*E = 1)
    (gram : Fᴴ * F = J * (D*D) * Jᴴ) :
    (F*J*E)ᴴ * (F*J*E) = 1 ∧ (F*J*E) * D * Jᴴ = F := by
  have k : (F*J)ᴴ * (F*J) = D*D := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ F,
        gram, Matrix.mul_assoc (J * (D * D)) Jᴴ J,hj,Matrix.mul_one,
        ← Matrix.mul_assoc,hj,Matrix.one_mul]
  have support : F*(J*Jᴴ) = F := by
    have a : (Fᴴ*F)*(J*Jᴴ) = Fᴴ*F := by
      rw [gram,← Matrix.mul_assoc,Matrix.mul_assoc (J * (D*D)) Jᴴ J,hj,Matrix.mul_one]
    rw [← sub_eq_zero,← Matrix.conjTranspose_mul_self_eq_zero]
    have z : Fᴴ*(F*(J*Jᴴ)-F) = 0 := by rw [Matrix.mul_sub,← Matrix.mul_assoc,a,sub_self]
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,z,Matrix.conjTranspose_mul,
        Matrix.mul_assoc,z,Matrix.mul_zero,sub_zero]
  constructor
  · rw [Matrix.conjTranspose_mul,he,Matrix.mul_assoc,← Matrix.mul_assoc (F*J)ᴴ (F*J),k,
        Matrix.mul_assoc D D,inv',Matrix.mul_one,inv]
  · rw [Matrix.mul_assoc (F*J) E D,inv,Matrix.mul_one,Matrix.mul_assoc,support]

theorem triple_impossible (x y z : X → ℝ)
    (hx : ∑ i, x i^2 = 1) (hy : ∑ i, y i^2 = 1) (hz : ∑ i, z i^2 = 1)
    (a : ∑ i, x i*y i = -1) (b : ∑ i, y i*z i = -1)
    (c : ∑ i, z i*x i = -1) : False := by
  have e (i : X) : (x i+y i+z i)^2 =
      x i^2 + y i^2 + z i^2 + 2*(x i*y i) + 2*(y i*z i) + 2*(z i*x i) := by ring
  have p : 0 ≤ ∑ i, (x i+y i+z i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,hx,hy,hz,a,b,c] at p
  norm_num at p

theorem forced (F : Matrix X Y ℝ) (C : Matrix X X ℝ) (h : Cᴴ = C)
    (e : (Fᴴ * F) * (Fᴴ * F) + Fᴴ * (C*C) * F = (Fᴴ * F) * (Fᴴ * F)) :
    C*F = 0 := by
  have a : Fᴴ * (C*C) * F = 0 := add_left_cancel (e.trans (add_zero _).symm)
  rw [← Matrix.conjTranspose_mul_self_eq_zero, Matrix.conjTranspose_mul, h]
  simpa only [Matrix.mul_assoc] using a

theorem branch {R : Type} [Fintype R] [DecidableEq R] (V : Matrix X Y ℝ)
    (C : Matrix Y R ℝ) (W : Matrix X R ℝ) (hv : Vᴴ * V = 1)
    (hw : Wᴴ * W = 1 - Cᴴ * C) (orth : Vᴴ * W = 0) :
    Vᴴ * (V*C + W) = C ∧ (V*C + W)ᴴ * (V*C + W) = 1 := by
  have rev : Wᴴ * V = 0 := by
    simpa using congrArg Matrix.conjTranspose orth
  have first : Vᴴ * (V*C + W) = C := by
    rw [Matrix.mul_add,orth,← Matrix.mul_assoc,hv,Matrix.one_mul,add_zero]
  refine ⟨first,?_⟩
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc,first,Matrix.mul_add Wᴴ,← Matrix.mul_assoc,rev,Matrix.zero_mul,
    zero_add,hw,add_sub_cancel]

#print axioms forced
#print axioms branch
#print axioms cross
#print axioms hidden_isometry
#print axioms triple_impossible
end
end Review.Panel
