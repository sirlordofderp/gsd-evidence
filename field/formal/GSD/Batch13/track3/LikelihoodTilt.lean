import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace GSD.B13.Development.Tilt

theorem chord {a b m x : ℚ} (ha : a ≤ x) (hb : x ≤ b) (hl : a ≤ m) (hu : m ≤ b) :
    (b-a)*|x-m| ≤ (b-x)*(m-a)+(x-a)*(b-m) := by
  rcases le_total x m with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]

theorem finite_deviation {ι : Type*} (s : Finset ι) (q x : ι → ℚ) (a b m : ℚ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hs : ∑ i ∈ s, q i = 1)
    (hm : ∑ i ∈ s, q i*x i = m) (hx : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b)
    (hl : a ≤ m) (hu : m ≤ b) :
    (b-a)*(∑ i ∈ s, q i * |x i-m|) ≤ 2*(b-m)*(m-a) := by
  have hp : ∀ i ∈ s, (b-a)*(q i*|x i-m|) ≤
      q i*(b*(m-a)-a*(b-m)) + (q i*x i)*((b-m)-(m-a)) := by
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (chord (hx i hi).1 (hx i hi).2 hl hu) (hq i hi)
    linarith only [hh]
  rw [Finset.mul_sum]
  calc
    _ ≤ _ := Finset.sum_le_sum hp
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs, hm]; ring

theorem sharp_envelope (u v m : ℚ) (hu : 0 < u) (hv : u < v) (hm : 0 < m) :
    (v^2-m)*(m-u^2)/((v^2-u^2)*m) ≤ (v-u)/(v+u) := by
  have h1 : 0 < (v^2-u^2)*m := mul_pos (by nlinarith [mul_pos (sub_pos.mpr hv) (show 0 < v+u by linarith)]) hm
  apply (div_le_div_iff h1 (show 0 < v+u by linarith)).mpr
  nlinarith only [mul_nonneg (show 0 ≤ v+u by linarith) (sq_nonneg (m-u*v))]

theorem normalized_tv_bound {ι : Type*} (s : Finset ι) (q x : ι → ℚ) (u v m : ℚ)
    (hu : 0 < u) (hv : u < v) (hmpos : 0 < m) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i = 1) (hm : ∑ i ∈ s, q i*x i = m)
    (hx : ∀ i ∈ s, u^2 ≤ x i ∧ x i ≤ v^2) (hl : u^2 ≤ m) (hh : m ≤ v^2) :
    (∑ i ∈ s, q i*|x i-m|)/(2*m) ≤ (v-u)/(v+u) := by
  have hb := finite_deviation s q x (u^2) (v^2) m hq hs hm hx hl hh
  apply le_trans _ (sharp_envelope u v m hu hv hmpos)
  have hgap : 0 < v^2-u^2 := by nlinarith [mul_pos (sub_pos.mpr hv) (show 0 < v+u by linarith)]
  apply (div_le_div_iff (show 0 < 2*m by linarith) (mul_pos hgap hmpos)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hb hmpos.le]

theorem endpoint_tilt_attains (u v : ℚ) (hu : 0 < u) (hv : u < v) :
    let q := v/(u+v)
    q*u^2+(1-q)*v^2 = u*v ∧
    (q*|u^2-u*v|+(1-q)*|v^2-u*v|)/(2*(u*v)) = (v-u)/(v+u) := by
  dsimp
  have hvp : 0 < v := lt_trans hu hv
  rw [abs_of_nonpos (show u^2-u*v ≤ 0 by nlinarith [mul_pos hu (sub_pos.mpr hv)]),
      abs_of_nonneg (show 0 ≤ v^2-u*v by nlinarith [mul_pos hvp (sub_pos.mpr hv)])]
  constructor <;> field_simp [show u+v ≠ 0 by linarith, show v+u ≠ 0 by linarith, hu.ne', hvp.ne'] <;> ring

end GSD.B13.Development.Tilt
