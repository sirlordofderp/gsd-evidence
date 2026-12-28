import MathlibTriangularSamples
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace UCFH.PrimeNewtonSamples

open BigOperators UCFH.TriangularSamples
variable {K : Type*} [Field K]

abbrev Digits (n p : Nat) := Fin n → Fin p

def height {n p : Nat} (a : Digits n p) : Nat := ∑ i, (a i).val

abbrev Lower (n p d : Nat) := {a : Digits n p // height a ≤ d}

def binomialValue {n p : Nat} (a x : Digits n p) : K :=
  ∏ i, (Nat.choose (x i).val (a i).val : K)

theorem binomial_diag {n p : Nat} (a : Digits n p) :
    binomialValue (K := K) a a = 1 := by
  simp [binomialValue]

theorem binomial_zero_of_coord_lt {n p : Nat} (a x : Digits n p) (i : Fin n)
    (h : (x i).val < (a i).val) : binomialValue (K := K) a x = 0 := by
  unfold binomialValue
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

theorem binomial_triangular {n p : Nat} (a x : Digits n p)
    (hne : x ≠ a) (hh : height x ≤ height a) :
    binomialValue (K := K) a x = 0 := by
  classical
  by_cases hcoord : ∃ i, (x i).val < (a i).val
  · rcases hcoord with ⟨i,hi⟩
    exact binomial_zero_of_coord_lt a x i hi
  · have hle (i : Fin n) : (a i).val ≤ (x i).val :=
      Nat.le_of_not_gt (fun h => hcoord ⟨i,h⟩)
    have hstrict : ∃ i, (a i).val < (x i).val := by
      by_contra hs
      apply hne
      funext i
      apply Fin.ext
      exact le_antisymm (Nat.le_of_not_gt (fun h => hs ⟨i,h⟩)) (hle i)
    rcases hstrict with ⟨i,hi⟩
    have hlt : height a < height x :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩
    exact False.elim ((Nat.not_lt_of_ge hh) hlt)

def lowerBasis (n p d : Nat) (a x : Lower n p d) : K :=
  binomialValue a.val x.val

theorem lower_newton_identifies (n p d : Nat) [Fintype (Lower n p d)] :
    Function.Injective (sample (lowerBasis (K := K) n p d)) := by
  apply sample_injective (fun x => height x.val)
  · intro i
    exact binomial_diag i.val
  · intro i j hij hle
    exact binomial_triangular j.val i.val (fun he => hij (Subtype.ext he)) hle

theorem lower_newton_bijective [Fintype K] (n p d : Nat) [Fintype (Lower n p d)] :
    Function.Bijective (sample (lowerBasis (K := K) n p d)) := by
  classical
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨lower_newton_identifies n p d, rfl⟩

#print axioms binomial_diag
#print axioms binomial_triangular
#print axioms lower_newton_identifies
#print axioms lower_newton_bijective

end UCFH.PrimeNewtonSamples
