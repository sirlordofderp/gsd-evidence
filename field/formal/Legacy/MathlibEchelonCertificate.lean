import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.Finset.Lattice
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace UCFH.EchelonCertificate

open BigOperators

variable {K I J : Type*} [Field K] [Fintype I] [LinearOrder I] [Preorder J]

theorem triangular_coefficients (pivot : I → J) (hp : StrictMono pivot)
    (rows : I → J → K)
    (hd : ∀ i, rows i (pivot i) ≠ 0)
    (hz : ∀ i j, j < pivot i → rows i j = 0)
    (a : I → K) (ha : (∑ i, a i • rows i) = 0) :
    ∀ i, a i = 0 := by
  classical
  intro k
  by_contra hk
  let active : Finset I := Finset.univ.filter (fun i => a i ≠ 0)
  have hne : active.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let i := active.min' hne
  have hi : i ∈ active := Finset.min'_mem active hne
  have hia : a i ≠ 0 := (Finset.mem_filter.mp hi).2
  have he := congrFun ha (pivot i)
  have he' : (∑ j : I, a j * rows j (pivot i)) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he
  have hs : (∑ j : I, a j * rows j (pivot i)) = a i * rows i (pivot i) := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      by_cases hn : a j = 0
      · rw [hn, zero_mul]
      · have hm : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        have hle : i ≤ j := Finset.min'_le active j hm
        have hlt : i < j := lt_of_le_of_ne hle (Ne.symm hj)
        rw [hz j (pivot i) (hp hlt), mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  exact (mul_ne_zero hia (hd i)) (hs.symm.trans he')

theorem echelon_independent (pivot : I → J) (hp : StrictMono pivot)
    (rows : I → J → K)
    (hd : ∀ i, rows i (pivot i) ≠ 0)
    (hz : ∀ i j, j < pivot i → rows i j = 0) :
    LinearIndependent K rows := by
  classical
  exact Fintype.linearIndependent_iff.mpr (triangular_coefficients pivot hp rows hd hz)

theorem echelon_rank_of_span (pivot : I → J) (hp : StrictMono pivot)
    (rows : I → J → K) (hd : ∀ i, rows i (pivot i) ≠ 0)
    (hz : ∀ i j, j < pivot i → rows i j = 0)
    (W : Submodule K (J → K)) (hspan : Submodule.span K (Set.range rows) = W) :
    FiniteDimensional.finrank K W = Fintype.card I := by
  rw [← hspan]
  exact finrank_span_eq_card (echelon_independent pivot hp rows hd hz)

#print axioms triangular_coefficients
#print axioms echelon_independent
#print axioms echelon_rank_of_span

end UCFH.EchelonCertificate
