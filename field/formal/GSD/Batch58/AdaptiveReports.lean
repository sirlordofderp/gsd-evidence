import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Review.Reports
noncomputable section
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Newest reply first. Each query may depend on every past reply.
def feasible (q : List ℝ → E) (e : ℝ) (x : E) : List ℝ → Prop
  | [] => True
  | y::ys => feasible q e x ys ∧ |⟪q ys, x⟫ - y| ≤ e

theorem zeros (q : List ℝ → E) (h : ∀ ys, ‖q ys‖ ≤ 1) (e : ℝ)
    (x : E) (hx : ‖x‖ ≤ e) (n : ℕ) : feasible q e x (List.replicate n 0) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [List.replicate_succ, feasible, sub_zero]
    exact ⟨ih,(abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (h _) (norm_nonneg x)).trans (by simpa))⟩

theorem indistinguishable (q : List ℝ → E) (h : ∀ ys, ‖q ys‖ ≤ 1) (e : ℝ)
    (x : E) (hx : ‖x‖ ≤ e) (n : ℕ) :
    ∃ ys, ys.length = n ∧ feasible q e x ys ∧ feasible q e 0 ys := by
  refine ⟨List.replicate n 0,by simp,zeros q h e x hx n,zeros q h e 0 ?_ n⟩
  simpa using (norm_nonneg x).trans hx

theorem coordinate {I : Type} [Fintype I] (x y : EuclideanSpace ℝ I) (e : ℝ)
    (he : 0 ≤ e) (h : ∀ i, |x i - y i| ≤ e) :
    ‖x-y‖ ≤ e * Real.sqrt (Fintype.card I) := by
  rw [EuclideanSpace.norm_eq]
  have a : (∑ i, ‖(x-y) i‖^2) ≤ ∑ _ : I, e^2 := by
    apply Finset.sum_le_sum
    intro i _
    have b : ‖(x-y) i‖ ≤ e := by simpa [Real.norm_eq_abs] using h i
    nlinarith [norm_nonneg ((x-y) i)]
  refine (Real.sqrt_le_sqrt a).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.sqrt_mul (by positivity),
    Real.sqrt_sq he,mul_comm]

theorem certify (x y : E) (r ε : ℝ) (h : ‖x-y‖ ≤ r) :
    (‖y‖+r ≤ ε → ‖x‖ ≤ ε) ∧ (ε < ‖y‖-r → ε < ‖x‖) := by
  have a := abs_le.mp ((abs_norm_sub_norm_le x y).trans h)
  constructor <;> intro <;> linarith

theorem opposite (q : List ℝ → E) (h : ∀ ys, ‖q ys‖ ≤ 1) (e : ℝ)
    (x : E) (hx : ‖x‖ ≤ e) (n : ℕ) (d : List ℝ → E) :
    ∃ ys : List ℝ, ys.length = n ∧ feasible q e x ys ∧ feasible q e (-x) ys ∧
      (‖x‖ ≤ ‖x - d ys‖ ∨ ‖x‖ ≤ ‖-x - d ys‖) := by
  refine ⟨List.replicate n 0, by simp, zeros q h e x hx n,
    zeros q h e (-x) (by simpa using hx) n, ?_⟩
  let y := d (List.replicate n 0)
  have a := norm_sub_le (x-y) (-x-y)
  rw [show x-y-(-x-y) = (2:ℝ) • x by rw [two_smul]; abel, norm_smul] at a
  norm_num at a
  change ‖x‖ ≤ ‖x-y‖ ∨ ‖x‖ ≤ ‖-x-y‖
  by_contra! b
  linarith

#print axioms opposite
#print axioms zeros
#print axioms indistinguishable
#print axioms coordinate
#print axioms certify
end
end Review.Reports
