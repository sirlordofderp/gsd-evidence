import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Review.Clock
noncomputable section
open Real
variable {I : Type} [Fintype I]
def variance (p x : I → ℝ) :=
  (∑ i, p i * (x i)^2) - (∑ i, p i * x i)^2

theorem pairs (p x : I → ℝ) (h : ∑ i, p i = 1) :
    variance p x = (∑ i, ∑ j, p i * p j * (x i - x j)^2)/2 := by
  have a (i j : I) : p i * p j * (x i - x j)^2 =
      p i*x i^2*p j + p i*(p j*x j^2) - 2*(p i*x i)*(p j*x j) := by ring
  simp only [a,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,h,variance]
  ring

theorem scale (p x y : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, p i = 1) (a : ∀ i j, c^2*(x i - x j)^2 ≤ (y i - y j)^2) :
    c^2 * variance p x ≤ variance p y := by
  rw [pairs p x h,pairs p y h,← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by norm_num)
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a i j) (mul_nonneg (hp i) (hp j))

def sample (t x : ℝ) := exp (-x*t)
lemma sq_sub_comm (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring
lemma slopes (m M t x y : ℝ) (ht : 0 ≤ t) (hx : m ≤ x) (hy : y ≤ M) (h : x ≤ y) :
    (t * sample t M)^2*(x-y)^2 ≤ (sample t x - sample t y)^2 ∧
    (sample t x - sample t y)^2 ≤ (t * sample t m)^2*(x-y)^2 := by
  have slope (a b : ℝ) : (b-a)*t*sample t b ≤ sample t a - sample t b := by
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp ((b-a)*t)) (exp_pos (-b*t)).le
    rw [← exp_add,show (b-a)*t + -b*t = -a*t by ring] at e
    unfold sample
    linarith
  have mono (a b : ℝ) (hab : a ≤ b) : sample t b ≤ sample t a :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) ht)
  have a : 0 ≤ (y-x)*t := mul_nonneg (sub_nonneg.mpr h) ht
  have l := (mul_le_mul_of_nonneg_left (mono y M hy) a).trans (slope x y)
  have u := mul_le_mul_of_nonneg_left (mono m x hx) a
  have z : sample t x - sample t y ≤ (y-x)*t*sample t m := by linarith [slope y x]
  rw [sq_sub_comm x y, ← mul_pow, ← mul_pow]
  rw [show t*sample t M*(y-x) = (y-x)*t*sample t M by ring,
    show t*sample t m*(y-x) = (y-x)*t*sample t m by ring]
  have l0 := mul_nonneg a (exp_pos (-M*t)).le
  change 0 ≤ (y-x)*t*sample t M at l0
  constructor <;> nlinarith

theorem calibratedBounds (p x : I → ℝ) (m M t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hx : ∀ i, m ≤ x i ∧ x i ≤ M) :
    (t*sample t M)^2 * variance p x ≤ variance p (sample t ∘ x) ∧
    variance p (sample t ∘ x) ≤ (t*sample t m)^2 * variance p x := by
  have b (i j : I) :
      (t*sample t M)^2*(x i-x j)^2 ≤ (sample t (x i) - sample t (x j))^2 ∧
      (sample t (x i)-sample t (x j))^2 ≤ (t*sample t m)^2*(x i-x j)^2 := by
    rcases le_total (x i) (x j) with e|e
    · exact slopes m M t _ _ ht (hx i).1 (hx j).2 e
    rw [sq_sub_comm (x i),sq_sub_comm (sample t (x i))]
    exact slopes m M t _ _ ht (hx j).1 (hx i).2 e
  refine ⟨scale p x _ _ hp h (fun i j => (b i j).1),?_⟩
  rw [pairs _ _ h,pairs _ x h,← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by norm_num)
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm ((t*sample t m)^2)]
  exact mul_le_mul_of_nonneg_left (b i j).2 (mul_nonneg (hp i) (hp j))

def K (p x : I → ℝ) (t : ℝ) := ∑ i, p i * sample t (x i)
theorem defect (p x : I → ℝ) (t : ℝ) :
    K p x (2*t) - (K p x t)^2 = variance p (sample t ∘ x) := by
  have a (z : ℝ) : sample (2*t) z = sample t z ^ 2 := by
    unfold sample
    rw [sq,← exp_add]; ring_nf
  simp only [K,a,variance,Function.comp_apply]

theorem active (p x : I → ℝ) (t : ℝ) (ht : 0 < t)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    K p x (2*t) - (K p x t)^2 = 0 ↔
    ∀ i j, 0 < p i → 0 < p j → x i = x j := by
  rw [defect,pairs p _ h,div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero,or_false,Function.comp_apply]
  have pos (i j : I) : 0 ≤ p i*p j*(sample t (x i)-sample t (x j))^2 :=
    mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)
  constructor
  · intro e i j hi hj
    have s := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => pos a b))).mp e i (Finset.mem_univ _)
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => pos i b)).mp s j (Finset.mem_univ _)
    have d := (mul_eq_zero.mp z).resolve_left (mul_pos hi hj).ne'
    have q := sub_eq_zero.mp (sq_eq_zero_iff.mp d)
    exact neg_injective (mul_right_cancel₀ ht.ne' (Real.exp_injective q))
  · intro a
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases (hp i).eq_or_lt with e|hi
    · simp [← e]
    rcases (hp j).eq_or_lt with e|hj
    · simp [← e]
    simp [a i j hi hj]

#print axioms active
#print axioms pairs
#print axioms scale
#print axioms calibratedBounds
#print axioms defect
end
end Review.Clock
