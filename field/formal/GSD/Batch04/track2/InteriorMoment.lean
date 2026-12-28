import Mathlib.Tactic

/-! C10/G1 specialized to E=[0,1] and φ(x)=x. For a fixed interior moment,
    testing *all* two-atom laws on this one fibre already characterizes
    affine expectations on the entire interval. No continuity assumed.
    This is not the arbitrary-E, multi-coordinate, or dynamical theorem. -/
namespace GSD.Omega50.Interior

theorem scalar_interior_closure (g : ℝ → ℝ) (m : ℝ) (hm : 0 < m) (hm1 : m < 1) :
    (∀ t x y : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      t*x+(1-t)*y = m → t*g x+(1-t)*g y = g m) ↔
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → g x = x*g 1+(1-x)*g 0) := by
  constructor
  · intro h x hx hx1
    have hc := h m 1 0 hm.le hm1.le zero_le_one le_rfl le_rfl zero_le_one (by ring)
    by_cases hxm : x ≤ m
    · have hd : 0 < 1-x := by linarith
      have ht : (m-x)/(1-x) ≤ 1 := by apply (div_le_iff hd).2; linarith
      have hp := h ((m-x)/(1-x)) 1 x (div_nonneg (sub_nonneg.mpr hxm) hd.le)
        ht zero_le_one le_rfl hx hx1 (by field_simp [ne_of_gt hd]; ring)
      field_simp [ne_of_gt hd] at hp
      apply mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hm1))
      calc
        (1-m)*g x = (1-x)*g m-(m-x)*g 1 := by linarith only [show (m-x)*g 1+(1-m)*g x=(1-x)*g m by linarith only [hp]]
        _ = (1-m)*(x*g 1+(1-x)*g 0) := by rw [← hc]; ring
    · have hxp : 0 < x := by linarith
      have ht : m/x ≤ 1 := by apply (div_le_iff hxp).2; linarith
      have hp := h (m/x) x 0 (div_nonneg hm.le hxp.le) ht hx hx1 le_rfl zero_le_one
        (by field_simp [ne_of_gt hxp])
      field_simp [ne_of_gt hxp] at hp
      apply mul_left_cancel₀ (ne_of_gt hm)
      calc
        m*g x = x*g m-(x-m)*g 0 := by linarith only [hp]
        _ = m*(x*g 1+(1-x)*g 0) := by rw [← hc]; ring
  · intro h t x y _ _ hx hx1 hy hy1 hmean
    rw [h x hx hx1, h y hy hy1, h m hm.le hm1.le]
    linear_combination (g 1-g 0)*hmean

end GSD.Omega50.Interior
#print axioms GSD.Omega50.Interior.scalar_interior_closure
