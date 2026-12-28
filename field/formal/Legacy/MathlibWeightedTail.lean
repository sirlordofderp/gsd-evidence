import MathlibBiasedRobust
import MathlibBinomialTail

open scoped BigOperators
namespace UCFH.BiasedRobust
open UCFH.RobustCounting

def term (b a r j : ℕ) : ℕ := Nat.choose r j * a^j * b^(r-j)
def weightedTail (b a r d : ℕ) : ℕ := ∑ j ∈ Finset.range d, term b a r j

theorem term_zero (b a r : ℕ) : term b a r 0 = b^r := by
  simp [term]

theorem term_pascal (b a r j : ℕ) :
    term b a (r+1) (j+1) = b * term b a r (j+1) + a * term b a r j := by
  have hmiss : b * term b a r (j+1) =
      Nat.choose r (j+1) * a^(j+1) * b^(r-j) := by
    by_cases h : j+1 ≤ r
    · have he : r-j = (r-(j+1))+1 := by omega
      unfold term
      rw [he]
      simp only [pow_succ]
      ac_rfl
    · have hz : Nat.choose r (j+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [term, hz]
  have hhit : a * term b a r j = Nat.choose r j * a^(j+1) * b^(r-j) := by
    simp only [term, pow_succ]
    ac_rfl
  rw [hmiss, hhit]
  simp only [term, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.add_mul]
  ac_rfl

theorem weighted_pascal (b a r d : ℕ) :
    weightedTail b a (r+1) d =
      b * weightedTail b a r d + a * weightedTail b a r (d-1) := by
  cases d with
  | zero => simp [weightedTail]
  | succ d =>
    simp only [weightedTail, Nat.succ_sub_one]
    rw [Finset.sum_range_succ' (term b a (r+1)) d,
        Finset.sum_range_succ' (term b a r) d]
    simp only [term_zero, term_pascal, Finset.sum_add_distrib, Nat.mul_add,
      scale_sum, pow_succ]
    ac_rfl

theorem bad_eq_weightedTail (N a r d : ℕ) :
    bad N a r d = weightedTail (N-a) a r d := by
  induction r generalizing d with
  | zero =>
    cases d with
    | zero => simp [bad, weightedTail]
    | succ d =>
      unfold weightedTail
      rw [Finset.sum_range_succ' (term (N-a) a 0) d]
      have hz : (∑ j ∈ Finset.range d, term (N-a) a 0 (j+1)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp [term, Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ j)]
      simp [bad, hz, term_zero]
  | succ r ih =>
    rw [bad, weighted_pascal, ih d, ih (d-1)]

#print axioms term_pascal
#print axioms weighted_pascal
#print axioms bad_eq_weightedTail

end UCFH.BiasedRobust
