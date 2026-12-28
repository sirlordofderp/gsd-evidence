import MathlibMetricScale
import MathlibReadoutDimension

open scoped BigOperators

namespace UCFH.Wave60

open UCFH.Wave40 UCFH.Wave41 UCFH.Wave42 UCFH.Wave45 UCFH.Wave59

universe u v w
variable {G : Type u} {I : Type v} {K : Type w}
variable [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype K]

theorem calibrated_energy_floor
    (χ : I → G → ℚ) (z : G → K → ℚ)
    (r : I → K → ℚ) (bias γ Λ : I → ℚ)
    (orth : ∀ i j, dot uniform (χ i) (χ j) = if i = j then 1 else 0)
    (bal : ∀ i, (∑ g : G, χ i g) = 0)
    (γ_nonneg : ∀ i, 0 ≤ γ i) (Λ_pos : ∀ i, 0 < Λ i)
    (readerBound : ∀ i, (∑ k : K, (r i k)^2) ≤ (Λ i)^2)
    (margin : ∀ i, γ i ≤ scoreMean (χ i) z (r i) (bias i)) :
    (∑ i : I, (γ i)^2 / (Λ i)^2) ≤ codeEnergy z := by
  have hsingle (i : I) : (γ i)^2 / (Λ i)^2 ≤
      ∑ k : K, (meanCoeff (χ i) z k)^2 := by
    let s := scoreMean (χ i) z (r i) (bias i)
    let e := ∑ k : K, (meanCoeff (χ i) z k)^2
    have hγs : γ i ≤ s := margin i
    have hsq : (γ i)^2 ≤ s^2 := by
      simp only [pow_two]
      exact mul_le_mul hγs hγs (γ_nonneg i) ((γ_nonneg i).trans hγs)
    have he : 0 ≤ e := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hb : s^2 ≤ (∑ k : K, (r i k)^2) * e :=
      scoreMean_norm_bound (χ i) z (r i) (bias i) (bal i)
    have h := hsq.trans (hb.trans (mul_le_mul_of_nonneg_right (readerBound i) he))
    apply (div_le_iff (pow_pos (Λ_pos i) 2)).mpr
    change (γ i)^2 ≤ e * (Λ i)^2
    rwa [mul_comm e]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hsingle i)
  refine hsum.trans ?_
  simp only [UCFH.Wave43.mean_apply]
  exact finite_coordinate_bessel uniform z χ uniform_nonnegative orth

#print axioms calibrated_energy_floor

end UCFH.Wave60
