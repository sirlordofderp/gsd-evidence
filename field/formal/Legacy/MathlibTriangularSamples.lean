import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.Fintype.Card

namespace UCFH.TriangularSamples

open BigOperators
variable {K I : Type*} [Field K] [Fintype I]

def sample (B : I → I → K) (a : I → K) (i : I) : K :=
  ∑ j, a j * B j i

theorem sample_injective (height : I → Nat) (B : I → I → K)
    (hdiag : ∀ i, B i i = 1)
    (htri : ∀ i j, i ≠ j → height i ≤ height j → B j i = 0) :
    Function.Injective (sample B) := by
  classical
  intro a b he
  have hstep : ∀ k : Nat, ∀ i, height i = k → a i = b i := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro l ih i hi
    have hzero : (∑ j, (a j - b j) * B j i) = 0 := by
      simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr (congrFun he i)
    have hs : (∑ j, (a j - b j) * B j i) = (a i - b i) * B i i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        by_cases hlt : height j < l
        · rw [ih (height j) hlt j rfl, sub_self, zero_mul]
        · have hle : height i ≤ height j := by rw [hi]; exact Nat.le_of_not_gt hlt
          rw [htri i j (Ne.symm hj) hle, mul_zero]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hs, hdiag i, mul_one] at hzero
    exact sub_eq_zero.mp hzero
  funext i
  exact hstep (height i) i rfl

theorem sample_bijective [Fintype K] (height : I → Nat) (B : I → I → K)
    (hdiag : ∀ i, B i i = 1)
    (htri : ∀ i j, i ≠ j → height i ≤ height j → B j i = 0) :
    Function.Bijective (sample B) := by
  classical
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sample_injective height B hdiag htri, rfl⟩

#print axioms sample_injective
#print axioms sample_bijective

end UCFH.TriangularSamples
