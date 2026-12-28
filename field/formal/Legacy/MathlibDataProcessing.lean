import MathlibStochasticFactorization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace UCFH.Wave79

open UCFH.Wave76

universe u v
variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

def push (p : X → ℚ) (K : X → Y → ℚ) (y : Y) : ℚ :=
  ∑ x : X, p x * K x y

def l1 (p q : X → ℚ) : ℚ := ∑ x : X, |p x - q x|

def tv (p q : X → ℚ) : ℚ := l1 p q / 2

theorem push_l1_contraction (p q : X → ℚ) (K : X → Y → ℚ)
    (stoch : RowStochastic K) : l1 (fun y => push p K y) (fun y => push q K y) ≤ l1 p q := by
  calc
    _ ≤ ∑ y : Y, ∑ x : X, |p x - q x| * K x y := by
      unfold l1
      apply Finset.sum_le_sum
      intro y _
      unfold push
      rw [← Finset.sum_sub_distrib]
      simp only [← sub_mul]
      calc
        _ ≤ ∑ x : X, |(p x - q x) * K x y| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x _
          rw [abs_mul, abs_of_nonneg (stoch.1 x y)]
    _ = l1 p q := by
      rw [Finset.sum_comm]
      unfold l1
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, stoch.2 x, mul_one]

theorem push_tv_contraction (p q : X → ℚ) (K : X → Y → ℚ)
    (stoch : RowStochastic K) : tv (fun y => push p K y) (fun y => push q K y) ≤ tv p q :=
  div_le_div_of_nonneg_right (push_l1_contraction p q K stoch) (by norm_num)

theorem push_mass (p : X → ℚ) (K : X → Y → ℚ) (stoch : RowStochastic K) :
    (∑ y : Y, push p K y) = ∑ x : X, p x := by
  unfold push
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, stoch.2 x, mul_one]

theorem event_le_tv (p q : X → ℚ) (hm : (∑ x : X, p x) = ∑ x : X, q x)
    (A : Finset X) : (∑ x ∈ A, p x) - (∑ x ∈ A, q x) ≤ tv p q := by
  have hzero : (∑ x : X, (p x - q x)) = 0 := by rw [Finset.sum_sub_distrib, hm, sub_self]
  have hpos (x : X) : 0 ≤ (|p x - q x| + (p x - q x)) / 2 := by
    have h := neg_abs_le (p x - q x)
    linarith only [h]
  have hpoint (x : X) : p x - q x ≤ (|p x - q x| + (p x - q x)) / 2 := by
    have h := le_abs_self (p x - q x)
    linarith only [h]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ A, (|p x - q x| + (p x - q x)) / 2 :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ ≤ ∑ x : X, (|p x - q x| + (p x - q x)) / 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hpos x)
    _ = tv p q := by
      unfold tv l1
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hzero, add_zero]

theorem two_distinct_targets_tv_lower (p q : X → ℚ) (K : X → Y → ℚ)
    (stoch : RowStochastic K) (a b : Y) (ab : a ≠ b) (ε : ℚ)
    (q_nonneg : ∀ x, 0 ≤ q x)
    (p_mass : (∑ x : X, p x) = 1) (q_mass : (∑ x : X, q x) = 1)
    (pa : 1 - ε ≤ push p K a) (qb : 1 - ε ≤ push q K b) :
    1 - 2 * ε ≤ tv p q := by
  classical
  have mq : (∑ y : Y, push q K y) = 1 := (push_mass q K stoch).trans q_mass
  have hq_nonneg (y : Y) : 0 ≤ push q K y :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (q_nonneg x) (stoch.1 x y))
  have hqa : push q K a ≤ ε := by
    have hh : (∑ y ∈ ({a,b} : Finset Y), push q K y) ≤ ∑ y : Y, push q K y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hq_nonneg y)
    rw [Finset.sum_pair ab, mq] at hh
    linarith only [hh, qb]
  have he := event_le_tv (fun y => push p K y) (fun y => push q K y)
    ((push_mass p K stoch).trans (p_mass.trans mq.symm)) ({a} : Finset Y)
  simp only [Finset.sum_singleton] at he
  have hbefore : 1 - 2 * ε ≤ tv (fun y => push p K y) (fun y => push q K y) := by
    linarith only [pa, hqa, he]
  exact hbefore.trans (push_tv_contraction p q K stoch)

#print axioms push_l1_contraction
#print axioms push_tv_contraction
#print axioms event_le_tv
#print axioms two_distinct_targets_tv_lower

end UCFH.Wave79
