import Mathlib.Tactic

namespace GSD09.TwoAnchors

noncomputable def score (a d n b : ℝ) := (n + a*b)/(d+a)

theorem difference {a d : ℝ} (ha : 0<a) (hd : 0≤d) (n b c : ℝ) :
    score a d n c - score a d n b = a*(c-b)/(d+a) := by
  unfold score; rw [← sub_div]; congr 1; ring

theorem recover {a d b c : ℝ} (ha : 0<a) (hd : 0≤d) (hb : c≠b) (n : ℝ) :
    a*((c-b)/(score a d n c-score a d n b)-1) = d ∧
    (d+a)*score a d n b-a*b = n := by
  rw [difference ha hd]
  have hda : d+a ≠ 0 := ne_of_gt (by linarith)
  have hcb : c-b ≠ 0 := sub_ne_zero.mpr hb
  constructor
  · field_simp [hcb,hda,ne_of_gt ha] <;> ring
  · unfold score; field_simp [hda] <;> ring

end GSD09.TwoAnchors
