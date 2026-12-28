import Mathlib.LinearAlgebra.FiniteDimensional

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave30

universe u v w z
variable {K : Type u} {V : Type v} {I : Type w} {G : Type z}
variable [Field K] [AddCommGroup V] [Module K V] [Fintype I]

theorem isolated_linearIndependent
    (v : I → V) (P : I → V →ₗ[K] V)
    (nonzero : ∀ i, v i ≠ 0)
    (keep : ∀ i, P i (v i) = v i)
    (kill : ∀ i j, j ≠ i → P i (v j) = 0) :
    LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hz : (∑ j : I, g j • P i (v j)) = 0 := by
    have h := congrArg (fun x : V => P i x) hg
    simpa only [map_sum, map_smul, map_zero] using h
  have hs : (∑ j : I, g j • P i (v j)) = g i • v i := by
    rw [Finset.sum_eq_single i]
    · rw [keep i]
    · intro j _ hji
      rw [kill i j hji, smul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hv : g i • v i = 0 := hs.symm.trans hz
  exact (smul_eq_zero.mp hv).resolve_right (nonzero i)

theorem isolated_card_le_finrank [FiniteDimensional K V]
    (v : I → V) (P : I → V →ₗ[K] V)
    (nonzero : ∀ i, v i ≠ 0)
    (keep : ∀ i, P i (v i) = v i)
    (kill : ∀ i j, j ≠ i → P i (v j) = 0) :
    Fintype.card I ≤ finrank K V :=
  (isolated_linearIndependent v P nonzero keep kill).fintype_card_le_finrank

theorem weighted_eigenvectors_isolate [Fintype G] [DecidableEq I]
    (v : I → V) (U : G → V →ₗ[K] V) (weight : I → G → K)
    (eig : G → I → K)
    (heig : ∀ g j, U g (v j) = eig g j • v j)
    (hnorm : ∀ i j, (∑ g : G, weight i g * eig g j) = if i = j then 1 else 0)
    (i j : I) :
    (∑ g : G, weight i g • U g (v j)) = if i = j then v j else 0 := by
  calc
    (∑ g : G, weight i g • U g (v j)) =
        ∑ g : G, (weight i g * eig g j) • v j := by
      apply Finset.sum_congr rfl
      intro g _
      rw [heig g j, smul_smul]
    _ = (∑ g : G, weight i g * eig g j) • v j := by
      rw [Finset.sum_smul]
    _ = if i = j then v j else 0 := by
      rw [hnorm i j]
      by_cases h : i = j <;> simp [h]

#print axioms isolated_linearIndependent
#print axioms isolated_card_le_finrank
#print axioms weighted_eigenvectors_isolate

end UCFH.Wave30
