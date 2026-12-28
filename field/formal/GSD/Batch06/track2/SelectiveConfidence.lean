import Mathlib.Tactic
namespace GSD.B06.Selection
open Finset
private def marked (b : Bool) (x : ℝ) := if b then x else 0

/-- A finite family of fallible guards; no independence or equiprobability. -/
theorem joint_bound {ι κ : Type*} (s : Finset ι) (K : Finset κ)
    (w : ι → ℝ) (serve bad : ι → Bool) (fails : κ → ι → Bool) (budget : κ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (served : ∀ i ∈ s, bad i = true → serve i = true)
    (sound : ∀ i ∈ s, bad i = true → ∃ k ∈ K, fails k i = true)
    (paid : ∀ k ∈ K, ∑ i ∈ s, marked (fails k i) (w i) ≤ budget k) :
    ∑ i ∈ s, marked (bad i) (w i) ≤
       min (∑ i ∈ s, marked (serve i) (w i)) (∑ k ∈ K,budget k) := by
  apply le_min
  · apply sum_le_sum; intro i hi
    cases h : bad i
    · cases serve i <;> simp [marked,hw i hi]
    · simp [marked,served i hi h]
  · calc ∑ i ∈ s, marked (bad i) (w i)
          ≤ ∑ i ∈ s, ∑ k ∈ K, marked (fails k i) (w i) := by
              apply sum_le_sum; intro i hi
              have nn : ∀ k ∈ K, 0 ≤ marked (fails k i) (w i) := by
                intro k _; cases fails k i <;> simp [marked,hw i hi]
              cases h : bad i
              · exact sum_nonneg nn
              · obtain ⟨k,hk,hf⟩ := sound i hi h
                have key := single_le_sum nn hk
                simpa [marked,hf] using key
        _ = ∑ k ∈ K, ∑ i ∈ s, marked (fails k i) (w i) := sum_comm
        _ ≤ ∑ k ∈ K,budget k := sum_le_sum paid

theorem conditional_bound (x p a : ℝ) (hp : 0 < p) (h : x ≤ min p a) :
    x/p ≤ min 1 (a/p) := by
  apply le_min
  · apply (div_le_iff hp).mpr; simpa using h.trans (min_le_left p a)
  · exact div_le_div_of_nonneg_right (h.trans (min_le_right p a)) hp.le

/-- Four finite population atoms: first-guard fail / second-guard fail /
served and sound / not served. Each atom in exactly one category. -/
theorem sharp_two_guards (p a b : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x y z u : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ u ∧
      x+y+z+u=1 ∧ x+y+z=p ∧ x≤a ∧ y≤b ∧
      x+y = min p (a+b) ∧ (x+y)/p=min 1 ((a+b)/p) := by
  let x := min p a
  let y := min (p-x) b
  have hx : 0 ≤ x := le_min hp.le ha
  have hx' : x ≤ p := min_le_left p a
  have hy : 0 ≤ y := le_min (sub_nonneg.mpr hx') hb
  have hy' : y ≤ p-x := min_le_left _ _
  have eq₁ : x+y = min p (a+b) := by
    dsimp [x,y]
    simp only [min_def]; split_ifs <;> linarith
  refine ⟨x,y,p-(x+y),1-p,hx,hy,by linarith,by linarith,by ring,by ring,
    min_le_right _ _,min_le_right _ _,eq₁,?_⟩
  rw [eq₁]
  by_cases h : p ≤ a+b
  · rw [min_eq_left h,div_self hp.ne',min_eq_left]; exact (le_div_iff hp).mpr (by linarith)
  · rw [min_eq_right (le_of_not_ge h),min_eq_right]; exact (div_le_iff hp).mpr (by linarith)

#print axioms joint_bound
#print axioms conditional_bound
#print axioms sharp_two_guards
end GSD.B06.Selection
