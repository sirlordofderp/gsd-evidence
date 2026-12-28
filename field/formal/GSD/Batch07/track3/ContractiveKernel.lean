import Mathlib.Tactic
open scoped BigOperators
namespace GSD7.Chart
noncomputable def K (u w : ℝ) := max (w-u) 0 * (1-u*w)

theorem antitone_position {u v w : ℝ} (h : u ≤ v) (hv : v ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    K v w ≤ K u w := by
  unfold K
  apply mul_le_mul (max_le_max_right 0 (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_right h hw]) _ (le_max_right _ _)
  exact sub_nonneg.2 ((mul_le_mul_of_nonneg_right hv hw).trans (by simpa using hw'))

theorem source_slope {u x y : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
     (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ K u y-K u x ∧ K u y-K u x ≤ (1-u^2)*(y-x) := by
  have basic : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 1+u by linarith)]
  by_cases g : y ≤ u
  · simp [K,max_eq_right (show y-u ≤ 0 by linarith),max_eq_right (show x-u ≤ 0 by linarith),mul_nonneg basic (sub_nonneg.mpr hxy)]
  · have uy : 0 ≤ y-u := by linarith
    by_cases q : x ≤ u
    · rw [K,K,max_eq_left uy,max_eq_right (show x-u ≤ 0 by linarith),zero_mul,sub_zero]
      constructor
      · exact mul_nonneg uy (by nlinarith [mul_le_mul_of_nonneg_left hy hu])
      · apply le_trans (mul_le_mul_of_nonneg_left (show 1-u*y ≤ 1-u^2 by nlinarith [mul_nonneg hu uy]) uy)
        nlinarith [mul_nonneg basic (show 0 ≤ u-x by linarith)]
    · have ux : 0 ≤ x-u := by linarith
      rw [K,K,max_eq_left uy,max_eq_left ux]
      have eqn : (y-u)*(1-u*y)-(x-u)*(1-u*x)=(y-x)*(1+u^2-u*(x+y)) := by ring
      rw [eqn]
      constructor
      · apply mul_nonneg (sub_nonneg.mpr hxy)
        nlinarith [sq_nonneg (1-u),mul_nonneg hu (show 0 ≤ 2-(x+y) by linarith)]
      · rw [mul_comm (1-u^2)]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxy)
        nlinarith [mul_nonneg hu (show 0 ≤ x+y-2*u by linarith)]

noncomputable def field {I : Type} [Fintype I] (p w : I → ℝ) (u : ℝ) :=
  1-u^2 + ∑ i, p i * K u (w i)

theorem field_contracts {I : Type} [Fintype I] (p w : I → ℝ) (hp : ∀ i,0 ≤ p i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) {u v : ℝ} (h : u ≤ v) (hv : v ≤ 1) :
    field p w v - field p w u ≤ -(u+v)*(v-u) := by
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (antitone_position h hv (hw i).1 (hw i).2) (hp i))
  unfold field; linarith only [e,show v^2-u^2=(u+v)*(v-u) by ring]
end GSD7.Chart

#print axioms GSD7.Chart.antitone_position
#print axioms GSD7.Chart.source_slope
#print axioms GSD7.Chart.field_contracts
