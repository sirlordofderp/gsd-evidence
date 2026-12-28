import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace UCFH.RandomizedAcquisition

variable {X Seed : Type*} [Fintype X] [Fintype Seed]

theorem expected_distinct_floor
    (weights : Seed → ℚ) (nonneg : ∀ s, 0 ≤ weights s)
    (total : (∑ s, weights s) = 1) (queries : Seed → Finset X)
    [DecidableEq X]
    (okZero : Seed → Bool) (okDelta : X → Seed → Bool) (eps : ℚ)
    (errZero : (∑ s, if okZero s then 0 else weights s) ≤ eps)
    (errDelta : ∀ x, (∑ s, if okDelta x s then 0 else weights s) ≤ eps)
    (coupled : ∀ x s, x ∉ queries s → okZero s = true → okDelta x s = false) :
    (Fintype.card X : ℚ) * (1-2*eps) ≤
      ∑ s, weights s * ((queries s).card : ℚ) := by
  classical
  have hit (x : X) : 1-2*eps ≤ ∑ s, if x ∈ queries s then weights s else 0 := by
    have hm : (∑ s, if x ∉ queries s then weights s else 0) ≤
        ∑ s, ((if okZero s then 0 else weights s) +
          (if okDelta x s then 0 else weights s)) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hmem : x ∈ queries s
      · cases hz : okZero s <;> cases hd : okDelta x s <;>
          simp [hmem,hz,hd] <;> linarith [nonneg s]
      · cases hz : okZero s with
        | false =>
          cases hd : okDelta x s
          · simp [hmem,hz,hd]; linarith [nonneg s]
          · simp [hmem,hz,hd]
        | true =>
          have hd := coupled x s hmem hz
          simp [hmem,hz,hd]
    rw [Finset.sum_add_distrib] at hm
    have hmiss : (∑ s, if x ∉ queries s then weights s else 0) ≤ 2*eps := by
      linarith [errDelta x]
    have hc : (∑ s, if x ∉ queries s then weights s else 0) +
        (∑ s, if x ∈ queries s then weights s else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← total]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : x ∈ queries s <;> simp [hs]
    linarith
  calc
    _ = ∑ _x : X, (1-2*eps) := by simp [nsmul_eq_mul]
    _ ≤ ∑ x : X, ∑ s, if x ∈ queries s then weights s else 0 :=
      Finset.sum_le_sum (fun x _ => hit x)
    _ = ∑ s, ∑ x : X, if x ∈ queries s then weights s else 0 := Finset.sum_comm
    _ = ∑ s, weights s * ((queries s).card : ℚ) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_filter]
      have hfilter : ((Finset.univ : Finset X).filter fun x => x ∈ queries s) = queries s := by
        ext x
        simp
      rw [hfilter]
      simp [nsmul_eq_mul, mul_comm]

#print axioms expected_distinct_floor

end UCFH.RandomizedAcquisition
