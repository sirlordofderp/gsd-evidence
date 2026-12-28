import Mathlib.Tactic

namespace GSD20.TriangleMenu

/-- Quadratic form used by the original three-state grounded-Laplacian control.
The edges are 1–2, 1–3 and 2–3, in that order, and node 3 is grounded. -/
noncomputable def detG (a b c : ℝ) : ℝ := a*b + a*c + b*c

noncomputable def dipoleCost (a b c u v : ℝ) : ℝ :=
  ((a+c)*u^2 + 2*a*u*v + (a+b)*v^2) / detG a b c

noncomputable def menu (a b c : ℝ) : ℝ :=
  dipoleCost a b c 1 (-1) + dipoleCost a b c 1 0 + dipoleCost a b c 0 1

/-- For any solution to the grounded Poisson equations, the formula equals
the source vector paired with the potential. -/
theorem grounded_identity {a b c u v x y : ℝ} (hd : detG a b c ≠ 0)
    (h₁ : (a+b)*x - a*y = u) (h₂ : (a+c)*y - a*x = v) :
    dipoleCost a b c u v = u*x + v*y := by
  rw [← h₁, ← h₂]
  unfold dipoleCost
  apply (div_eq_iff hd).2
  unfold detG
  ring

theorem menu_identity {a b c : ℝ} (hd : detG a b c ≠ 0) :
    menu a b c = 2*(a+b+c) / detG a b c := by
  unfold menu dipoleCost
  field_simp
  ring

/-- The exact triangle minimum and equality case. detG>0 admits a
two-edge tree but excludes isolated vertices. The total budget is saturated. -/
theorem triangle_optimum {a b c : ℝ} (hs : 0 < a+b+c) (hd : 0 < detG a b c) :
    6/(a+b+c) ≤ menu a b c ∧
      (6/(a+b+c) = menu a b c ↔ a=b ∧ b=c) := by
  rw [menu_identity (ne_of_gt hd)]
  constructor
  · apply (div_le_div_iff hs hd).2
    unfold detG
    nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
  · rw [div_eq_div_iff (ne_of_gt hs) (ne_of_gt hd)]
    unfold detG
    constructor
    · intro h
      constructor
      · by_contra hne
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
          sq_nonneg (a-c), sq_nonneg (b-c)]
      · by_contra hne
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
          sq_nonneg (a-c), sq_nonneg (a-b)]
    · rintro ⟨rfl, rfl⟩
      ring

/-- On a tree, equality in the distinct lower bound occurs at an equal split.
Other absent-edge choices are relabelings of this three-state problem. -/
theorem path_optimum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    8/(a+b) ≤ menu a b 0 ∧ (8/(a+b) = menu a b 0 ↔ a=b) := by
  have hd : 0 < detG a b 0 := by simpa [detG] using mul_pos ha hb
  rw [menu_identity (ne_of_gt hd)]
  simp only [add_zero, detG, mul_zero]
  have hs := add_pos ha hb
  have hp := mul_pos ha hb
  constructor
  · apply (div_le_div_iff hs hp).2
    nlinarith [sq_nonneg (a-b)]
  · rw [div_eq_div_iff (ne_of_gt hs) (ne_of_gt hp)]
    constructor
    · intro h
      by_contra hne
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    · rintro rfl
      ring

end GSD20.TriangleMenu
