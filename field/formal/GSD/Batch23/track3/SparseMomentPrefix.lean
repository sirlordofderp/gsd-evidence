import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open scoped BigOperators
open Polynomial Finset

namespace GSD.B23.SparseMomentPrefix

section Field
variable {K : Type*} [Field K] [DecidableEq K]

def moment (U : Finset K) (w : K → K) (k : ℕ) : K :=
  ∑ x ∈ U, w x * x^k

theorem moment_extend (U S : Finset K) (w : K → K)
    (h : U ⊆ S) (hz : ∀ x ∉ U, w x = 0) (k : ℕ) :
    moment U w k = moment S w k := by
  unfold moment
  exact Finset.sum_subset h (by intro x _ hx; simp [hz x hx])

/-- Weighted evaluations of all polynomials below the degree cap
are determined by the supplied consecutive native moments. -/
theorem weighted_eval_eq (U : Finset K) (w v : K → K) (m : ℕ)
    (hm : ∀ k < m, moment U w k = moment U v k)
    (p : K[X]) (hp : p.natDegree < m) :
    (∑ x ∈ U, w x * p.eval x) = ∑ x ∈ U, v x * p.eval x := by
  have expansion (q : K → K) :
      (∑ x ∈ U, q x * p.eval x) =
        ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k * moment U q k := by
    calc
      _ = ∑ x ∈ U, q x * (∑ k ∈ Finset.range (p.natDegree+1), p.coeff k * x^k) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Polynomial.eval_eq_sum_range]
      _ = _ := by
        simp only [moment, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro x _
        ring
  rw [expansion, expansion]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hm k (by have h := Finset.mem_range.mp hk; omega)]

/-- The product over the other points isolates any chosen atom.
No distinctness hypothesis beyond finset semantics is needed. -/
noncomputable def isolate (U : Finset K) (x : K) : K[X] :=
  ∏ y ∈ U.erase x, (X - C y)

theorem isolate_degree (U : Finset K) (x : K) (hx : x ∈ U) :
    (isolate U x).natDegree < U.card := by
  calc
    (isolate U x).natDegree ≤ ∑ i ∈ U.erase x, ((X : K[X]) - C i).natDegree :=
      Polynomial.natDegree_prod_le (U.erase x) (fun y => (X : K[X]) - C y)
    _ = (U.erase x).card := by simp
    _ < _ := by have hc := Finset.card_erase_add_one hx; omega

theorem isolate_zero (U : Finset K) (x y : K) (hy : y ∈ U) (hne : y ≠ x) :
    (isolate U x).eval y = 0 := by
  simp only [isolate, Polynomial.eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,hy⟩) (sub_self y)

theorem isolate_nonzero (U : Finset K) (x : K) :
    (isolate U x).eval x ≠ 0 := by
  simp only [isolate, Polynomial.eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr (fun _ hy => sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)

theorem finite_weight_uniqueness (U : Finset K) (w v : K → K)
    (hm : ∀ k < U.card, moment U w k = moment U v k) (x : K) (hx : x ∈ U) :
    w x = v x := by
  have h := weighted_eval_eq U w v U.card hm (isolate U x) (isolate_degree U x hx)
  have one (q : K → K) : (∑ y ∈ U, q y * (isolate U x).eval y) =
      q x * (isolate U x).eval x := by
    apply Finset.sum_eq_single_of_mem x hx
    intro y hy hne
    rw [isolate_zero U x y hy hne, mul_zero]
  rw [one, one] at h
  exact (mul_left_inj' (isolate_nonzero U x)).mp h

/-- Source uniqueness direction: given two finite masses on one field, each
supported on at most s distinct points, equality of moments 0,...,2s−1
determines every weight, including points outside either declared support. -/
theorem sparse_prefix_unique (s : ℕ) (U V : Finset K) (w v : K → K)
    (hU : U.card ≤ s) (hV : V.card ≤ s)
    (hw : ∀ x ∉ U, w x = 0) (hv : ∀ x ∉ V, v x = 0)
    (hm : ∀ k < 2*s, moment U w k = moment V v k) : w = v := by
  ext x
  by_cases hx : x ∈ U ∪ V
  · apply finite_weight_uniqueness (U ∪ V) w v _ x hx
    have hc : (U ∪ V).card ≤ U.card + V.card := Finset.card_union_le U V
    intro k hk
    rw [← moment_extend U (U ∪ V) w (Finset.subset_union_left U V) hw,
        ← moment_extend V (U ∪ V) v (Finset.subset_union_right U V) hv]
    exact hm k (by omega)
  · have h' : x ∉ U ∧ x ∉ V := by simpa only [Finset.mem_union, not_or] using hx
    rw [hw x h'.1, hv x h'.2]

/-- The recurrence left-hand side reads only moments with indices j+d. -/
def recurrence (U : Finset K) (w : K → K) (p : K[X]) (j : ℕ) : K :=
  ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d * moment U w (j+d)

theorem recurrence_eq_weighted_eval (U : Finset K) (w : K → K) (p : K[X]) (j : ℕ) :
    recurrence U w p j = ∑ x ∈ U, (w x * p.eval x) * x^j := by
  unfold recurrence moment
  simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro d _
  rw [pow_add]
  ring

/-- A nonzero recurrence polynomial of degree at most the known true
support size has no roots other than the actual support. -/
theorem recurrence_roots_exact (U : Finset K) (w : K → K) (p : K[X])
    (hp : p ≠ 0) (hd : p.natDegree ≤ U.card) (hw : ∀ x ∈ U, w x ≠ 0)
    (hr : ∀ j < U.card, recurrence U w p j = 0) :
    p.roots.toFinset = U := by
  have hsub : U ⊆ p.roots.toFinset := by
    intro x hx
    have hm : ∀ j < U.card, moment U (fun y => w y * p.eval y) j =
        moment U (fun _ => (0 : K)) j := by
      intro j hj
      simp only [moment, zero_mul, Finset.sum_const_zero]
      exact (recurrence_eq_weighted_eval U w p j).symm.trans (hr j hj)
    have he := finite_weight_uniqueness U (fun y => w y * p.eval y) (fun _ => (0:K)) hm x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact (mul_eq_zero.mp he).resolve_left (hw x hx)
  exact (Finset.eq_of_subset_of_card_le hsub
    (p.roots.toFinset_card_le.trans ((Polynomial.card_roots' p).trans hd))).symm

/-- The support product witnesses existence of a monic recurrence, whose
checked equations involve moments through degree at most 2(card U)−1. -/
theorem monic_recurrence_exists (U : Finset K) (w : K → K) :
    ∃ p : K[X], p.Monic ∧ p.natDegree = U.card ∧
      ∀ j < U.card, recurrence U w p j = 0 := by
  let p : K[X] := ∏ x ∈ U, (X - C x)
  have hp : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)
  have hd : p.natDegree = U.card := by
    change (∏ x ∈ U, ((X : K[X]) - C x)).natDegree = U.card
    rw [Polynomial.natDegree_prod_of_monic U (fun x => (X : K[X]) - C x) (fun x _ => monic_X_sub_C x)]
    simp
  refine ⟨p,hp,hd,?_⟩
  intro j _
  rw [recurrence_eq_weighted_eval]
  apply Finset.sum_eq_zero
  intro x hx
  have hzero : p.eval x = 0 := by
    simp only [p, Polynomial.eval_prod, eval_X, eval_C, eval_sub]
    exact Finset.prod_eq_zero hx (sub_self x)
  simp [hzero]

end Field
end GSD.B23.SparseMomentPrefix
