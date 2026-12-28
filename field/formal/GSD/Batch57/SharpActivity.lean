import SixLabels
import Mathlib.Tactic

namespace Review.Sharp
noncomputable section
open Real
def cap (x : ℝ) := x * tanh (x/2)

lemma half (x : ℝ) : tanh (x/2) = (exp x - 1)/(exp x + 1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  have h : exp x = exp (x/2)*exp (x/2) := by rw [← exp_add]; ring_nf
  rw [h]
  field_simp

lemma mono {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : cap x < cap y := by
  unfold cap
  rw [half,half]
  have e := exp_lt_exp.mpr h
  have a : 1 ≤ exp x := by simpa using exp_le_exp.mpr hx
  have l : (exp x - 1)/(exp x + 1) < (exp y - 1)/(exp y + 1) := by
    rw [div_lt_div_iff (by linarith) (by linarith)]
    nlinarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left l.le hx)
    (mul_lt_mul_of_pos_right h (div_pos (by linarith) (by linarith)))

lemma oriented (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : y ≤ x) :
    (x-y)*log (x/y) = (x+y)*cap |log (x/y)| := by
  have a := log_nonneg (show 1 ≤ x/y by rw [le_div_iff hy]; simpa)
  rw [abs_of_nonneg a,cap,half,exp_log (div_pos hx hy)]
  field_simp
  ring

theorem edge (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x-y)*log (x/y) = (x+y)*cap |log (x/y)| := by
  rcases le_total y x with h|h
  · exact oriented x y hx hy h
  have a := oriented y x hy hx h
  rw [show log (y/x) = -log (x/y) by rw [log_div hy.ne' hx.ne',log_div hx.ne' hy.ne']; ring,
    abs_neg, add_comm y] at a
  rw [← a]
  ring

theorem sharp {I : Type} (s : Finset I) (t a : I → ℝ) (M : ℝ)
    (h : ∀ i ∈ s, 0 < t i ∧ 0 ≤ a i ∧ a i ≤ M) :
    (∑ i ∈ s, t i * cap (a i)) ≤ (∑ i ∈ s, t i) * cap M ∧
    ((∑ i ∈ s, t i * cap (a i)) = (∑ i ∈ s, t i) * cap M ↔ ∀ i ∈ s, a i = M) := by
  have le : ∀ i ∈ s, t i * cap (a i) ≤ t i * cap M := by
    intro i hi
    obtain ⟨ht,ha,hm⟩ := h i hi
    rcases hm.eq_or_lt with e|l
    · rw [e]
    exact (mul_lt_mul_of_pos_left (mono ha l) ht).le
  rw [Finset.sum_mul]
  refine ⟨Finset.sum_le_sum le, (Finset.sum_eq_sum_iff_of_le le).trans ?_⟩
  constructor
  · intro he i hi
    obtain ⟨ht,ha,hm⟩ := h i hi
    exact hm.eq_or_lt.resolve_right (fun l => (mul_lt_mul_of_pos_left (mono ha l) ht).ne (he i hi))
  · intro he i hi
    rw [he i hi]

theorem attain (A M : ℝ) (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y = A ∧ log (x/y) = M ∧
      (x-y)*log (x/y) = A*cap M := by
  let y := A/(exp M+1)
  have hy : 0 < y := by dsimp only [y]; positivity
  have hx := mul_pos (exp_pos M) hy
  have h : exp M*y+y = A := by rw [← add_one_mul]; exact mul_div_cancel₀ A (by positivity)
  have l : log (exp M*y/y) = M := by rw [mul_div_cancel_right₀ _ hy.ne',log_exp]
  refine ⟨_,_,hx,hy,h,l,?_⟩
  rw [edge _ _ hx hy,h,l,abs_of_nonneg hm]

theorem ring_attains (A M : ℝ) (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y = A ∧ log (x/y) = M ∧
      GSD31.HiddenCycle.edgeLogSum x y = A*cap M := by
  obtain ⟨x,y,hx,hy,s,l,e⟩ := attain A M ha hm
  exact ⟨x,y,hx,hy,s,l,(GSD31.HiddenCycle.imbalance x y hx hy).trans e⟩

theorem subtract {I : Type} (s : Finset I) (t a : I → ℝ) (M : ℝ)
    (h : ∀ i ∈ s, 0 < t i ∧ 0 ≤ a i ∧ a i ≤ M)
    (f : ℝ) (hf : 0 < f) :
    (f-f)*log (f/f) + (∑ i ∈ s, t i * cap (a i)) ≤
      (((f+f) + ∑ i ∈ s, t i) - (f+f)) * cap M := by
  rw [edge _ _ hf hf, div_self hf.ne', log_one, abs_zero]
  simpa [cap] using (sharp s t a M h).1

#print axioms ring_attains
#print axioms subtract
#print axioms edge
#print axioms sharp
#print axioms attain
end
end Review.Sharp
