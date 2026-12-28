import Mathlib.Tactic
namespace GSD18.MixtureCalibration
def mix (p g : ℚ) := (1-p)*g + p/2
theorem pointwise (p g : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    |g - mix p g| ≤ p/2 ∧ (g - mix p g)^2 ≤ p/4 := by
  have lower : -(p/2) ≤ g - mix p g := by unfold mix; nlinarith [mul_nonneg hp hg]
  have upper : g - mix p g ≤ p/2 := by unfold mix; nlinarith [mul_nonneg hp (sub_nonneg.mpr hg')]
  constructor
  · exact abs_le.mpr ⟨lower,upper⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr lower),
                mul_nonneg hp (sub_nonneg.mpr hp')]
theorem averaged {I : Type} (s : Finset I) (w p g : I → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    (∑ i ∈ s, w i * |g i - mix (p i) (g i)|) ≤ (∑ i ∈ s,w i * p i)/2 ∧
    (∑ i ∈ s, w i * (g i - mix (p i) (g i))^2) ≤ (∑ i ∈ s,w i * p i)/4 := by
  constructor
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have h := (pointwise _ _ (hp i hi).1 (hp i hi).2 (hg i hi).1 (hg i hi).2).1
    calc
     _ ≤ w i * (p i / 2) := mul_le_mul_of_nonneg_left h (hw i hi)
     _ = _ := by ring
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have h := (pointwise _ _ (hp i hi).1 (hp i hi).2 (hg i hi).1 (hg i hi).2).2
    calc
     _ ≤ w i * (p i / 4) := mul_le_mul_of_nonneg_left h (hw i hi)
     _ = _ := by ring
end GSD18.MixtureCalibration
