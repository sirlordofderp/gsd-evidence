import MathlibThreshold
import MathlibAffineFourier

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave38

universe u v w
variable {E : Type u} {G : Type v} {I : Type w}
variable [AddCommGroup E] [Module ℚ E] [Group G] [Fintype G]

theorem aggregate_coefficient_nonzero
    (weight : G → ℚ) (z : G → E) (read : E →ₗ[ℚ] ℚ) (bias : ℚ)
    (balance : (∑ g : G, weight g) = 0)
    (aggregate : 0 < ∑ g : G, weight g * (read (z g) + bias)) :
    UCFH.Wave34.coeff weight z ≠ 0 := by
  intro hz
  have hz' : UCFH.Wave33Threshold.coefficient weight z = 0 := hz
  rw [UCFH.Wave33Threshold.affine_score_weighted, balance,
    zero_mul, add_zero, hz', map_zero] at aggregate
  exact (lt_irrefl (0 : ℚ)) aggregate

theorem margin_partition_positive [DecidableEq G] (score : G → ℚ) (good bad : Finset G)
    (partition : good ∪ bad = Finset.univ) (sep : Disjoint good bad)
    (γ B : ℚ) (hg : ∀ g ∈ good, γ ≤ score g)
    (hb : ∀ g ∈ bad, -B ≤ score g)
    (budget : B * (bad.card : ℚ) < γ * (good.card : ℚ)) :
    0 < ∑ g : G, score g := by
  classical
  have goodBound : γ * (good.card : ℚ) ≤ ∑ g ∈ good, score g := by
    calc
      γ * (good.card : ℚ) = ∑ _g ∈ good, γ := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ g ∈ good, score g := Finset.sum_le_sum hg
  have badBound : -(B * (bad.card : ℚ)) ≤ ∑ g ∈ bad, score g := by
    calc
      -(B * (bad.card : ℚ)) = ∑ _g ∈ bad, -B := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ g ∈ bad, score g := Finset.sum_le_sum hb
  have hsum : (∑ g ∈ good, score g) + (∑ g ∈ bad, score g) =
      ∑ g : G, score g := by
    rw [← Finset.sum_union sep, partition]
  exact (by simpa only [sub_eq_add_neg] using sub_pos.mpr budget : 
    0 < γ * (good.card : ℚ) + -(B * (bad.card : ℚ))).trans_le
    ((add_le_add goodBound badBound).trans_eq hsum)

theorem aggregate_character_dimension [Fintype I] [FiniteDimensional ℚ E]
    (χ : I → G → ℚ) (z : G → E) (T : G → E →ₗ[ℚ] E) (b : G → E)
    (read : I → E →ₗ[ℚ] ℚ) (bias : I → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hnz : ∀ i g, χ i g ≠ 0)
    (hdistinct : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g)
    (hnontrivial : ∀ i, ∃ g, χ i g ≠ 1)
    (heq : ∀ h g, z (h⁻¹ * g) = T h (z g) + b h)
    (aggregate : ∀ i, 0 < (∑ g : G, χ i g * (read i (z g) + bias i)) /
      (Fintype.card G : ℚ)) :
    Fintype.card I ≤ finrank ℚ E := by
  have hc : 0 < (Fintype.card G : ℚ) := by exact_mod_cast Fintype.card_pos
  have hbal : ∀ i, (∑ g : G, χ i g) = 0 := by
    intro i
    obtain ⟨g, hg⟩ := hnontrivial i
    exact UCFH.Wave31.nontrivial_character_sum_zero (χ i) (hmul i) g hg
  apply UCFH.Wave34.affine_character_dimension χ z T b hmul hnz hdistinct
    (ne_of_gt hc) hbal heq
  intro i
  apply aggregate_coefficient_nonzero (χ i) z (read i) (bias i) (hbal i)
  by_contra! h
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h (le_of_lt hc))) (aggregate i)

#print axioms aggregate_coefficient_nonzero
#print axioms margin_partition_positive
#print axioms aggregate_character_dimension

end UCFH.Wave38
