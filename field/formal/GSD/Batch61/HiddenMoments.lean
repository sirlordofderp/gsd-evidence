import MixedPanel
import Mathlib.Tactic
namespace Review.Hidden
open Matrix
open scoped Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem curvature (L : Matrix X Y ℝ) (A : Matrix X X ℝ)
    (hl : Lᴴ * L = 1) (ha : Aᴴ = A) :
    (GSD31.ProjectionDefect.escape L A)ᴴ * GSD31.ProjectionDefect.escape L A =
    Lᴴ * (A*A) * L -
      GSD31.ProjectionDefect.comp L A * GSD31.ProjectionDefect.comp L A :=
  Review.Panel.cross L A A hl ha

theorem inverse_blocks (D K : Matrix X X ℝ) (B : Matrix X Y ℝ)
    (C E : Matrix Y Y ℝ) (F : Matrix Y X ℝ)
    (inv : E*C=1) (top : D*K+B*F=1) (bot : Bᴴ*K+C*F=0) :
    F = -(E*Bᴴ*K) ∧ (D-B*E*Bᴴ)*K = 1 := by
  have e : F = -(E*Bᴴ*K) := by
    have h := congrArg (fun M => E*M) bot
    dsimp at h
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,inv,Matrix.one_mul,
      Matrix.mul_zero,add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨e,?_⟩
  rw [e,Matrix.mul_neg] at top
  rw [Matrix.sub_mul]
  simpa only [sub_eq_add_neg,Matrix.mul_assoc] using top

theorem same_zero (x y m M : ℝ) (hm : 0 < m) (hM : 0 < M)
    (lo : x/M ≤ y) (hi : y ≤ x/m) : x=0 ↔ y=0 := by
  rw [div_le_iff hM] at lo
  rw [le_div_iff hm] at hi
  constructor
  · intro h
    subst x
    exact le_antisymm (nonpos_of_mul_nonpos_left hi hm) (nonneg_of_mul_nonneg_left lo hM)
  · intro h
    subst y
    rw [zero_mul] at lo hi
    exact le_antisymm lo hi

theorem kernel_example :
    let b := fun x : ℚ × ℚ => x.1
    let k := fun x : ℚ × ℚ => ((3*x.1-x.2)/7,(-x.1+8/3*x.2)/7)
    b (0,1) = 0 ∧ b (k (0,1)) ≠ 0 ∧ b (1,3) ≠ 0 ∧ b (k (1,3)) = 0 := by
  norm_num

theorem krylov (a b c : ℝ) (x : a+3*b+10*c=0) (y : b+6*c=0) (z : c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  exact ⟨by linarith,by linarith,z⟩

theorem affine_bound {I : Type} [Fintype I] (p x g : I → ℝ)
    (a b : ℝ) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (supp : ∀ i, g i ≤ a + b*x i) :
    ∑ i, p i*g i ≤ a + b*(∑ i, p i*x i) := by
  have e (i : I) : p i*g i ≤ p i*a+b*(p i*x i) := by
    nlinarith [mul_le_mul_of_nonneg_left (supp i) (hp i)]
  simpa only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,one,one_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => e i)

#print axioms curvature
#print axioms inverse_blocks
#print axioms same_zero
#print axioms kernel_example
#print axioms krylov
#print axioms affine_bound
end
end Review.Hidden
