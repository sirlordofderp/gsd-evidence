import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Review.Retention
noncomputable section
open Real
def support (t u x : ℝ) := exp (-(t/u)) * (1+t/u^2*(x-u))

theorem tangent_strict (t u x : ℝ) (ht : 0 < t) (hu : t ≤ u) (hx : 0 < x)
    (ne : x ≠ u) : exp (-(t/x)) < support t u x := by
  have hp := lt_of_lt_of_le ht hu
  let z := t/x-t/u
  let a := 1+t/u^2*(x-u)
  have nz : z ≠ 0 := by
    intro e
    have b := (div_eq_div_iff hx.ne' hp.ne').mp (sub_eq_zero.mp e)
    exact ne (mul_left_cancel₀ ht.ne' b.symm)
  have apos : 0 < a := by
    have b : 0 < u*(u-t)+t*x := add_pos_of_nonneg_of_pos
      (mul_nonneg hp.le (sub_nonneg.mpr hu)) (by positivity)
    dsimp only [a]
    field_simp
    nlinarith
  have b : 1 ≤ a*(z+1) := by
    have w : a*(z+1)-1 = t*(x-u)^2*(u-t)/(x*u^3) := by
      dsimp only [a,z]
      field_simp
      ring
    have p := sub_nonneg.mpr hu
    exact sub_nonneg.mp (w.symm ▸ (show 0 ≤ t*(x-u)^2*(u-t)/(x*u^3) by positivity))
  have k : 1 < a*exp z := lt_of_le_of_lt b (mul_lt_mul_of_pos_left (add_one_lt_exp nz) apos)
  have eq : exp (-(t/x)) * (a*exp z) = support t u x := by
    unfold support
    rw [mul_left_comm, ← exp_add,show -(t/x)+z= -(t/u) by dsimp [z]; ring]
    exact mul_comm _ _
  rw [← eq]
  exact lt_mul_of_one_lt_right (exp_pos _) k

variable {I : Type} [Fintype I]
theorem frontier (p x : I → ℝ) (t u : ℝ) (ht : 0 < t) (hu : t ≤ u)
    (hx : ∀ i, 0 < x i) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) :
    let S := ∑ i, p i*x i
    (∑ i, p i * exp (-(t/x i))) ≤ support t u S ∧
    ((∑ i, p i * exp (-(t/x i))) = support t u S ↔ ∀ i, 0 < p i → x i = u) := by
  have s : (∑ i, p i * support t u (x i)) = support t u (∑ i, p i*x i) := by
    have step (i : I) : p i * support t u (x i) =
        exp (-(t/u)) * (p i + t/u^2 * (p i*x i - p i*u)) := by unfold support; ring
    simp only [step,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,one,one_mul]
    rfl
  dsimp only
  rw [← s]
  have le (i : I) (_ : i ∈ Finset.univ) :
      p i * exp (-(t/x i)) ≤ p i * support t u (x i) := by
    apply mul_le_mul_of_nonneg_left _ (hp i)
    by_cases hi : x i = u
    · simp [hi,support]
    · exact (tangent_strict t u _ ht hu (hx i) hi).le
  refine ⟨Finset.sum_le_sum le,?_,?_⟩
  · intro eq i hi
    by_contra bad
    have l := mul_lt_mul_of_pos_left (tangent_strict t u _ ht hu (hx i) bad) hi
    exact (Finset.sum_lt_sum le ⟨i, Finset.mem_univ _, l⟩).ne eq
  · intro h
    apply Finset.sum_congr rfl
    intro i _
    rcases (hp i).eq_or_lt with hz|hz
    · simp [← hz]
    · simp [h i hz,support]

theorem two_pieces (t S : ℝ) (ht : 0 < t) :
    support t t S = S/(exp 1 * t) ∧ support t S S = exp (-(t/S)) := by
  refine ⟨?_, by simp [support]⟩
  unfold support
  rw [div_self ht.ne',exp_neg]
  field_simp
  ring

theorem readout (k : ℝ) (h : 0 ≤ k) :
    |(1+k)/2-(1-k)/2|=k ∧ ((1-(1+k)/2)+(1-k)/2)/2=(1-k)/2 := by
  exact ⟨by rw [show (1+k)/2-(1-k)/2=k by ring,abs_of_nonneg h], by ring⟩

#print axioms tangent_strict
#print axioms frontier
#print axioms two_pieces
#print axioms readout
end
end Review.Retention
