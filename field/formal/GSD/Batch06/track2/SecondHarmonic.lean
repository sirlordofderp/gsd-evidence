import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
namespace GSD.B06.Harmonic
open Finset Complex
open scoped ComplexConjugate

/-- Upper disk for the second Fourier moment of any finite unit-circle law. -/
theorem feasible_disk {ι : Type*} (s : Finset ι) (p : ι → ℝ) (z : ι → ℂ) (c q : ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hunit : ∀ i ∈ s, normSq (z i) = 1)
    (mass : ∑ i ∈ s, p i = 1) (mean : ∑ i ∈ s, (p i:ℂ)*z i = c)
    (second : ∑ i ∈ s, (p i:ℂ)*z i^2 = q) :
    ‖q-c^2‖ ≤ 1-normSq c := by
  have cmass : ∑ i ∈ s,(p i:ℂ) = 1 := by exact_mod_cast mass
  have center (i : ι) : (p i:ℂ)*(z i-c)^2 =
    (p i:ℂ)*z i^2 + ((p i:ℂ)*z i)*(-2*c)+(p i:ℂ)*c^2 := by ring
  have cent : ∑ i ∈ s,(p i:ℂ)*(z i-c)^2 = q-c^2 := by
    simp_rw [center]
    simp only [sum_add_distrib,← sum_mul,cmass,mean,second]; ring
  have xy : ∑ i ∈ s,p i*((z i)*(conj c)).re = normSq c := by
    calc
      _ = (∑ i ∈ s,((p i:ℂ)*z i)*(conj c)).re := by
        rw [Complex.re_sum]; apply sum_congr rfl; intro i _
        rw [mul_assoc,Complex.mul_re]; simp
      _ = _ := by rw [← sum_mul, mean, Complex.mul_conj]; simp
  have identity (i : ι) (hi : i ∈ s) : p i*normSq (z i-c) =
      p i + p i*normSq c + (p i*(z i*conj c).re)*(-2) := by
    rw [normSq_sub, hunit i hi]; ring
  have tot : ∑ i ∈ s,p i*normSq (z i-c) = 1-normSq c := by
    rw [sum_congr rfl identity]
    simp only [sum_add_distrib,← sum_mul,mass,xy]; ring
  rw [← cent, ← tot]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum; intro i hi
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (hp i hi)]
  rw [Complex.normSq_eq_norm_sq]

/-- Opposite endpoints for any real mean in [-1,1]: the horizontal law uses
±1 with unequal weights, the vertical law uses conjugate points with equal weights. -/
theorem antipodal_laws (c : ℝ) (hc : |c| ≤ 1) :
    ∃ (w : ℝ) (u v : ℂ), 0 ≤ w ∧ w ≤ 1 ∧
     (w:ℂ)*1+(1-(w:ℂ))*(-1)=(c:ℂ) ∧
     (w:ℂ)*1^2+(1-(w:ℂ))*(-1)^2=1 ∧
     normSq u = 1 ∧ normSq v = 1 ∧ (u+v)/2=(c:ℂ) ∧
     (u^2+v^2)/2=2*(c:ℂ)^2-1 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hc
  let h := Real.sqrt (1-c^2)
  have hh : h^2 = 1-c^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (show 0 ≤ 1+c by linarith)])
  let u : ℂ := ⟨c,h⟩
  let v : ℂ := ⟨c,-h⟩
  refine ⟨(c+1)/2,u,v,by linarith,by linarith,?_,?_,?_,?_,?_,?_⟩
  · push_cast; ring
  · ring
  · simp [u,normSq_apply]; nlinarith
  · simp [v,normSq_apply]; nlinarith
  · apply (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
    apply Complex.ext <;> simp [u,v,Complex.mul_re,Complex.mul_im]; ring
  · apply (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
    apply Complex.ext <;> simp [u,v,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith

theorem opposite_ends_barrier (c : ℝ) (answer : ℂ) :
    1-c^2 ≤ max ‖(1:ℂ)-answer‖ ‖(2*(c:ℂ)^2-1)-answer‖ := by
  have tri := dist_triangle (1:ℂ) answer (2*(c:ℂ)^2-1)
  simp only [dist_eq_norm] at tri
  have castEq : (1:ℂ) - (2*(c:ℂ)^2-1) = ((2*(1-c^2):ℝ):ℂ) := by push_cast;ring
  rw [castEq,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev answer] at tri
  have h1 := le_max_left ‖(1:ℂ)-answer‖ ‖(2*(c:ℂ)^2-1)-answer‖
  have h2 := le_max_right ‖(1:ℂ)-answer‖ ‖(2*(c:ℂ)^2-1)-answer‖
  linarith [le_abs_self (2*(1-c^2))]

#print axioms feasible_disk
#print axioms antipodal_laws
#print axioms opposite_ends_barrier
end GSD.B06.Harmonic
