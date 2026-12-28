import MathlibIsolation
import MathlibCharacters

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave32

universe u v w z
variable {K : Type u} {V : Type v} {I : Type w} {G : Type z}
variable [Field K] [AddCommGroup V] [Module K V] [Fintype I] [Group G] [Fintype G]

noncomputable def weightedOperator
    (T : G → V →ₗ[K] V) (w : G → K) : V →ₗ[K] V where
  toFun := fun x => ∑ g : G, w g • T g x
  map_add' := by
    intro x y
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    change (∑ g : G, w g • T g (a • x)) = a • (∑ g : G, w g • T g x)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [map_smul, smul_comm (w g) a]

theorem character_eigenvector_projection [DecidableEq I]
    (T : G → V →ₗ[K] V) (v : I → V) (χ : I → G → K)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hnz : ∀ i g, χ i g ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ h, χ i h ≠ χ j h)
    (hcard : (Fintype.card G : K) ≠ 0)
    (heig : ∀ g i, T g (v i) = χ i g • v i)
    (i j : I) :
    weightedOperator T (fun g => ((Fintype.card G : K)⁻¹) / χ i g) (v j) =
      if i = j then v j else 0 := by
  let weights : I → G → K := fun k g => ((Fintype.card G : K)⁻¹) / χ k g
  change (∑ g : G, weights i g • T g (v j)) = if i = j then v j else 0
  exact UCFH.Wave30.weighted_eigenvectors_isolate v T weights
    (fun g k => χ k g) heig
    (UCFH.Wave31.normalized_character_weights χ hmul hnz distinct hcard) i j

theorem character_eigenvectors_independent
    (T : G → V →ₗ[K] V) (v : I → V) (χ : I → G → K)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hnz : ∀ i g, χ i g ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ h, χ i h ≠ χ j h)
    (hcard : (Fintype.card G : K) ≠ 0)
    (heig : ∀ g i, T g (v i) = χ i g • v i)
    (hvec : ∀ i, v i ≠ 0) :
    LinearIndependent K v := by
  classical
  let P : I → V →ₗ[K] V :=
    fun i => weightedOperator T (fun g => ((Fintype.card G : K)⁻¹) / χ i g)
  apply UCFH.Wave30.isolated_linearIndependent v P hvec
  · intro i
    change weightedOperator T (fun g => ((Fintype.card G : K)⁻¹) / χ i g) (v i) = v i
    rw [character_eigenvector_projection T v χ hmul hnz distinct hcard heig, if_pos rfl]
  · intro i j hji
    change weightedOperator T (fun g => ((Fintype.card G : K)⁻¹) / χ i g) (v j) = 0
    rw [character_eigenvector_projection T v χ hmul hnz distinct hcard heig,
      if_neg (Ne.symm hji)]

theorem character_eigenvector_dimension [FiniteDimensional K V]
    (T : G → V →ₗ[K] V) (v : I → V) (χ : I → G → K)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hnz : ∀ i g, χ i g ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ h, χ i h ≠ χ j h)
    (hcard : (Fintype.card G : K) ≠ 0)
    (heig : ∀ g i, T g (v i) = χ i g • v i)
    (hvec : ∀ i, v i ≠ 0) :
    Fintype.card I ≤ finrank K V :=
  (character_eigenvectors_independent T v χ hmul hnz distinct hcard heig hvec).fintype_card_le_finrank

#print axioms character_eigenvector_projection
#print axioms character_eigenvectors_independent
#print axioms character_eigenvector_dimension

end UCFH.Wave32
