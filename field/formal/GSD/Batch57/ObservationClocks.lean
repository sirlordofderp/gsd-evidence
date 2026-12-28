import CompressionDefect
import Mathlib.Tactic

namespace Review.Clocks
open Matrix
open scoped Matrix
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem all_starts (F : Matrix I J ℝ) (T : Matrix I I ℝ)
    (hi : Fᴴ * F = 1) (hr : Tᴴ = T) :
    Fᴴ * (T*T) * F - (Fᴴ*T*F)*(Fᴴ*T*F) = 0 ↔
      ∀ n : ℕ, Fᴴ * T^n = (Fᴴ*T*F)^n * Fᴴ := by
  rw [GSD7.Compression.zero_iff_invariant F T hi hr]
  constructor
  · intro h
    have step := congrArg Matrix.conjTranspose h
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hr] at step
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
      exact (congrArg (fun Z => (Fᴴ*T*F)^n * Z) step).trans
        (Matrix.mul_assoc _ _ _).symm
  · intro h
    have a := congrArg Matrix.conjTranspose (h 1)
    simp only [pow_one,conjTranspose_mul,conjTranspose_conjTranspose,hr] at a
    simpa only [Matrix.mul_assoc] using a

theorem separate (K : Finset ℕ) (x y p : ℝ)
    (sep : x ≠ y → ∃ k ∈ K, x^k ≠ y^k)
    (obs : ∀ k ∈ K, (x^k-y^k)*p = 0) : (x-y)*p = 0 := by
  by_cases e : x = y
  · simp [e]
  obtain ⟨k,h,d⟩ := sep e
  rw [(mul_eq_zero.mp (obs k h)).resolve_left (sub_ne_zero.mpr d),mul_zero]

theorem bound (K : Finset ℕ) (x y p c : ℝ)
    (cal : x ≠ y → c^2 ≤ ∑ k ∈ K, ((x^k-y^k)/(x-y))^2) :
    c^2*((x-y)*p)^2 ≤ ∑ k ∈ K, ((x^k-y^k)*p)^2 := by
  by_cases e : x = y
  · simp [e]
  refine le_trans (mul_le_mul_of_nonneg_right (cal e) (sq_nonneg _)) ?_
  rw [Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl (fun k _ => by
    rw [← mul_pow,← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr e)]))

theorem aggregate (K : Finset ℕ) (x : I → ℝ) (p : I → I → ℝ) (c : ℝ)
    (cal : ∀ i j, x i ≠ x j → c^2 ≤ ∑ k ∈ K, ((x i^k-x j^k)/(x i-x j))^2) :
    c^2*(∑ i, ∑ j, ((x i-x j)*p i j)^2) ≤
      ∑ k ∈ K, ∑ i, ∑ j, ((x i^k-x j^k)*p i j)^2 := by
  rw [Finset.mul_sum,Finset.sum_comm (s := K)]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.sum_comm (s := K)]
  exact Finset.sum_le_sum fun j _ => bound K _ _ _ _ (cal i j)

def swap (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/4+a/2,1/4,1/4,1/4-a/2; 1/4,1/4-a/2,1/4+a/2,1/4;
    1/4,1/4+a/2,1/4-a/2,1/4; 1/4-a/2,1/4,1/4,1/4+a/2]
def keep (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/4+a/2,1/4,1/4,1/4-a/2; 1/4,1/4+a/2,1/4-a/2,1/4;
    1/4,1/4-a/2,1/4+a/2,1/4; 1/4-a/2,1/4,1/4,1/4+a/2]
theorem even (a : ℝ) (n : ℕ) : swap a ^ (2*n) = keep a ^ (2*n) := by
  have h : swap a ^ 2 = keep a ^ 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq,Matrix.mul_apply,Fin.sum_univ_succ,swap,keep] <;> ring
  rw [pow_mul,pow_mul,h]
theorem distinguish (a : ℝ) (ha : 0 < a) :
    swap a 0 0 + swap a 0 1 ≠ swap a 1 0 + swap a 1 1 ∧
    keep a 0 0 + keep a 0 1 = keep a 1 0 + keep a 1 1 := by
  simp [swap,keep]
  constructor <;> linarith

theorem stochastic (a : ℝ) (ha : 0 < a) (hu : a < 1/2) (i : Fin 4) :
    (∑ j, swap a i j) = 1 ∧ (∑ j, keep a i j) = 1 ∧
    ∀ j, 0 < swap a i j ∧ 0 < keep a i j := by
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> simp [swap,Fin.sum_univ_succ] <;> ring
  · fin_cases i <;> simp [keep,Fin.sum_univ_succ] <;> ring
  · intro j
    fin_cases i <;> fin_cases j <;> constructor <;> norm_num [swap,keep] <;> linarith

theorem calibrated (p q m u v a : ℝ) (hp : 0 < p) (hu : p ≤ 1)
    (hm : 0 < m) (hq : m ≤ q) (err : |u-v| ≤ a) :
    |Real.sqrt (p/q)*u - Real.sqrt (p/q)*v| ≤ a / Real.sqrt m := by
  have hq' := hm.trans_le hq
  have h : p/q ≤ 1/m := (div_le_div_iff hq' hm).mpr
    ((mul_le_mul_of_nonneg_right hu hm.le).trans (by simpa using hq))
  have b := Real.sqrt_le_sqrt h
  rw [Real.sqrt_div (show (0:ℝ) ≤ 1 by norm_num),Real.sqrt_one] at b
  rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul b err (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem drift (H E : ℕ → ℝ) (b x ρ : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ ρ)
    (h0 : H 0 = 0) (e0 : E 0 = 0)
    (hs : ∀ t, H (t+1) ≤ b*x+ρ*H t) (es : ∀ t, E (t+1) ≤ E t+b*H t)
    (n : ℕ) :
    E n ≤ b^2*x * ∑ t ∈ Finset.range n, ∑ j ∈ Finset.range t, ρ^j := by
  have h (t : ℕ) : H t ≤ b*x * ∑ j ∈ Finset.range t, ρ^j := by
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      refine (hs t).trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih hr) _).trans_eq ?_)
      rw [Finset.sum_range_succ']
      simp only [pow_succ',← Finset.mul_sum,pow_zero]
      ring
  induction n with
  | zero => simp [e0]
  | succ n ih =>
    refine (es n).trans ((add_le_add ih (mul_le_mul_of_nonneg_left (h n) hb)).trans_eq ?_)
    rw [Finset.sum_range_succ]
    ring
#print axioms stochastic
#print axioms calibrated
#print axioms drift
#print axioms all_starts
#print axioms separate
#print axioms bound
#print axioms aggregate
#print axioms even
#print axioms distinguish
end
end Review.Clocks
