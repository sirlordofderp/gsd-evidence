import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

namespace UCFH.PrimeReducedEvaluation

open Polynomial
variable {K : Type*} [Field K] [Fintype K]

theorem zero_of_small_degree_eval (f : Polynomial K)
    (hd : f.natDegree < Fintype.card K) (hz : ∀ a : K, f.eval a = 0) : f = 0 := by
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
    (f := fun x : K => x) Function.injective_id hz hd

theorem eq_of_small_degree_eval (f g : Polynomial K)
    (hf : f.natDegree < Fintype.card K) (hg : g.natDegree < Fintype.card K)
    (he : ∀ a : K, f.eval a = g.eval a) : f = g := by
  apply sub_eq_zero.mp
  apply zero_of_small_degree_eval (f - g)
  · exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨hf, hg⟩)
  · intro a
    rw [Polynomial.eval_sub, he a, sub_self]

theorem reduced_eval_injective :
    Function.Injective (fun f : {f : Polynomial K // f.natDegree < Fintype.card K} =>
      fun x : K => f.val.eval x) := by
  intro f g h
  exact Subtype.ext (eq_of_small_degree_eval f.val g.val f.property g.property (congrFun h))

theorem zmod_reduced_eval_injective (p : Nat) [Fact (Nat.Prime p)] :
    Function.Injective (fun f : {f : Polynomial (ZMod p) // f.natDegree < p} =>
      fun x : ZMod p => f.val.eval x) := by
  intro f g h
  apply Subtype.ext
  apply eq_of_small_degree_eval
  · simpa [ZMod.card] using f.property
  · simpa [ZMod.card] using g.property
  · exact congrFun h

#print axioms zero_of_small_degree_eval
#print axioms eq_of_small_degree_eval
#print axioms reduced_eval_injective
#print axioms zmod_reduced_eval_injective

end UCFH.PrimeReducedEvaluation
