import MathlibRobustCounting
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators
namespace UCFH.RobustCounting

def binomialTail (r d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, Nat.choose r j

theorem binomial_tail_step (r d : ℕ) :
    binomialTail (r+1) d = binomialTail r d + binomialTail r (d-1) := by
  cases d with
  | zero => simp [binomialTail]
  | succ d =>
    simp only [binomialTail, Nat.succ_sub_one]
    rw [Finset.sum_range_succ' (fun j => Nat.choose (r+1) j) d]
    rw [Finset.sum_range_succ' (fun j => Nat.choose r j) d]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Finset.sum_add_distrib]
    ac_rfl

theorem tail_eq_binomial (r d : ℕ) : tail r d = binomialTail r d := by
  induction r generalizing d with
  | zero =>
    cases d with
    | zero => simp [tail, binomialTail]
    | succ d =>
      unfold binomialTail
      rw [Finset.sum_range_succ' (fun j => Nat.choose 0 j) d]
      have hz : (∑ j ∈ Finset.range d, Nat.choose 0 (j+1)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ j)
      rw [hz]
      simp [tail]
  | succ r ih =>
    rw [tail, binomial_tail_step, ih d, ih (d-1)]

#print axioms binomial_tail_step
#print axioms tail_eq_binomial

end UCFH.RobustCounting
