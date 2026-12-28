import MathlibSelectorRank

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave45

universe u v w
variable {G : Type u} {I : Type v} {K : Type w}
variable [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype K]

open UCFH.Wave40 UCFH.Wave41 UCFH.Wave42

def scoreMean (χ : G → ℚ) (z : G → K → ℚ) (r : K → ℚ) (bias : ℚ) : ℚ :=
  (Fintype.card G : ℚ)⁻¹ * ∑ g : G, χ g * ((∑ k : K, r k * z g k) + bias)

theorem scoreMean_coordinates (χ : G → ℚ) (z : G → K → ℚ)
    (r : K → ℚ) (bias : ℚ) (hbal : (∑ g : G, χ g) = 0) :
    scoreMean χ z r bias = ∑ k : K, r k * meanCoeff χ z k := by
  unfold scoreMean
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hbal, zero_mul, add_zero]
  calc
    _ = (Fintype.card G : ℚ)⁻¹ * ∑ g : G, ∑ k : K, r k * (χ g * z g k) := by
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (Fintype.card G : ℚ)⁻¹ * ∑ k : K, ∑ g : G, r k * (χ g * z g k) := by
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
      unfold meanCoeff UCFH.Wave34.coeff
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      ring

theorem scoreMean_norm_bound (χ : G → ℚ) (z : G → K → ℚ)
    (r : K → ℚ) (bias : ℚ) (hbal : (∑ g : G, χ g) = 0) :
    (scoreMean χ z r bias)^2 ≤ (∑ k : K, (r k)^2) *
      ∑ k : K, (meanCoeff χ z k)^2 := by
  rw [scoreMean_coordinates χ z r bias hbal]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r (meanCoeff χ z)

theorem selected_readout_dimension
    (χ : I → G → ℚ) (z : G → K → ℚ)
    (T : G → (K → ℚ) →ₗ[ℚ] (K → ℚ)) (b : G → K → ℚ)
    (r : I → K → ℚ) (bias : I → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i))
    (hbal : ∀ i, (∑ x : G, χ i x) = 0)
    (hsq : ∀ i g, χ i g * χ i g = 1)
    (hne : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g)
    (keep : Finset I) (R gap : ℚ)
    (upd : (∑ k : K, dot productWeight
       (fun t => residual z T b t.1 t.2 k)
       (fun t => residual z T b t.1 t.2 k)) ≤ R)
    (rg : R < gap)
    (strong : ∀ i ∈ keep,
      gap * (∑ k : K, (r i k)^2) ≤ (scoreMean (χ i) z (r i) (bias i))^2 ∧
        0 < ∑ k : K, (r i k)^2) :
    keep.card ≤ finrank ℚ (K → ℚ) := by
  have hl : Fintype.card {i : I // i ∈ keep} ≤ finrank ℚ (K → ℚ) := by
    apply UCFH.Wave44.approximate_affine_dimension
      (fun i : {i : I // i ∈ keep} => χ i) z T b
      (fun i => hmul i) (fun i => hbal i) (fun i => hsq i) ?_ gap ?_ (upd.trans_lt rg)
    · intro i j hij
      exact hne i j (fun he => hij (Subtype.ext he))
    · intro i
      obtain ⟨hm, hp⟩ := strong i i.property
      have hb := scoreMean_norm_bound (χ i) z (r i) (bias i) (hbal i)
      have h := hm.trans hb
      rw [mul_comm gap] at h
      exact le_of_mul_le_mul_left h hp
  simpa using hl

#print axioms scoreMean_coordinates
#print axioms scoreMean_norm_bound
#print axioms selected_readout_dimension

end UCFH.Wave45
