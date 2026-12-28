import Mathlib.Tactic
/-! C45/G1: a finite-law proof of the sharp two-moment upper bound for the
mass at endpoint 1, with two-point extremizers. -/
namespace GSD.B05.Omega50.Endpoint
open Finset
theorem endpoint_mass_upper {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (m v : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : m < 1) (hv : m^2 ≤ v)
    (unit : ∑ i ∈ s, p i = 1) (mean : ∑ i ∈ s, p i*x i = m)
    (second : ∑ i ∈ s, p i*x i^2 = v) :
    (∑ i ∈ s, if x i = 1 then p i else 0) ≤ (v-m^2)/(1-2*m+v) := by
  let d := 1-2*m+v
  have hd : 0 < d := by dsimp [d]; nlinarith [sq_pos_of_pos (sub_pos.mpr hm)]
  have h : (∑ i ∈ s, (if x i = 1 then p i else 0)*d^2) ≤
      ∑ i ∈ s, p i*(((1-m)*x i)-(m-v))^2 := by
    apply sum_le_sum
    intro i hi
    split_ifs with hxi
    · rw [hxi]; dsimp [d]; ring_nf; rfl
    · simp only [zero_mul]; exact mul_nonneg (hp i hi) (sq_nonneg _)
  have id : ∀ i, p i*(((1-m)*x i)-(m-v))^2 =
      (p i*x i^2)*(1-m)^2 + (p i*x i)*(-2*(1-m)*(m-v)) + p i*(m-v)^2 :=
    fun i => by ring
  simp_rw [id] at h
  simp only [sum_add_distrib, ← sum_mul, unit, mean, second, one_mul] at h
  have expr : v*(1-m)^2 + m*(-2*(1-m)*(m-v))+(m-v)^2 = (v-m^2)*d := by dsimp [d]; ring
  rw [expr, pow_two] at h
  rw [le_div_iff hd]
  exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using h : _ * d ≤ _ * d) hd

theorem upper_attained (m v : ℝ) (hm1 : m < 1)
    (hv : m^2 ≤ v) (hv1 : v ≤ m) :
    let b := (v-m^2)/(1-2*m+v)
    let t := (m-v)/(1-m)
    0 ≤ b ∧ b < 1 ∧ 0 ≤ t ∧ t < 1 ∧ (1-b)*t+b = m ∧ (1-b)*t^2+b = v := by
  dsimp
  have h1 : 0 < 1-m := by linarith
  have hD : 0 < 1-2*m+v := by nlinarith [sq_pos_of_pos h1]
  refine ⟨div_nonneg (sub_nonneg.mpr hv) hD.le, ?_, div_nonneg (sub_nonneg.mpr hv1) h1.le,
    ?_, ?_, ?_⟩
  · apply (div_lt_iff hD).mpr; nlinarith [sq_pos_of_pos h1]
  · apply (div_lt_iff h1).mpr; nlinarith
  · field_simp [hD.ne', h1.ne']; ring
  · field_simp [hD.ne', h1.ne']; ring

theorem zero_attained (m v : ℝ) (h0 : 0 < m) (hv : m^2 ≤ v) (hvm : v < m) :
    let a := v/m
    let q := m^2/v
    0 < a ∧ a < 1 ∧ 0 < q ∧ q ≤ 1 ∧ q*a = m ∧ q*a^2 = v := by
  dsimp
  have vpos : 0 < v := lt_of_lt_of_le (sq_pos_of_pos h0) hv
  refine ⟨div_pos vpos h0, (div_lt_one h0).mpr hvm, div_pos (sq_pos_of_pos h0) vpos,
    (div_le_one vpos).mpr hv, ?_, ?_⟩ <;> field_simp [h0.ne',vpos.ne'] <;> ring
theorem boundary_mass_eq_mean {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (same : ∑ i ∈ s, p i*x i^2 = ∑ i ∈ s, p i*x i) :
    (∑ i ∈ s, if x i = 1 then p i else 0) = ∑ i ∈ s, p i*x i := by
  have eid : ∀ i, p i*x i*(1-x i) = p i*x i - p i*x i^2 := fun i => by ring
  have tot : ∑ i ∈ s, p i*x i*(1-x i) = 0 := by simp_rw [eid]; rw [sum_sub_distrib,same,sub_self]
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i hi =>
    mul_nonneg (mul_nonneg (hp i hi) (hx i hi).1) (sub_nonneg.mpr (hx i hi).2))).mp tot
  apply sum_congr rfl; intro i hi
  split_ifs with h
  · simp [h]
  · exact ((mul_eq_zero.mp (h0 i hi)).resolve_right (sub_ne_zero.mpr (Ne.symm h))).symm
end GSD.B05.Omega50.Endpoint
#print axioms GSD.B05.Omega50.Endpoint.endpoint_mass_upper
#print axioms GSD.B05.Omega50.Endpoint.upper_attained
#print axioms GSD.B05.Omega50.Endpoint.zero_attained
#print axioms GSD.B05.Omega50.Endpoint.boundary_mass_eq_mean
