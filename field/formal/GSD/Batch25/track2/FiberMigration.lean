import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GSD25.FiberMigration

/- An antipodal operation and the exact observational fiber relation.
No continuity is required in the decoder contract below. -/
variable {X C : Type}

/-- A mean for each realized fiber, arbitrary only on unrealized codes. -/
noncomputable def avgDecoder (flip : X → X) (enc : X → C) (q : X → ℝ) (c : C) : ℝ := by
  classical
  exact if h : ∃ x, enc x = c
    then (q (Classical.choose h) + q (flip (Classical.choose h)))/2
    else 0

/-- Regardless of which representative is chosen, the midpoint is the
same on a two-point antipodal fiber. -/
theorem average_on_input (flip : X → X) (enc : X → C) (q : X → ℝ)
    (inv : ∀ x, flip (flip x) = x)
    (fiber : ∀ x y, enc x = enc y → y = x ∨ y = flip x)
    (x : X) :
    avgDecoder flip enc q (enc x) = (q x + q (flip x))/2 := by
  classical
  let h : ∃ y, enc y = enc x := ⟨x,rfl⟩
  unfold avgDecoder
  rw [dif_pos h]
  have hr := Classical.choose_spec h
  rcases fiber x (Classical.choose h) hr.symm with hh|hh
  · rw [hh]
  · rw [hh, inv, add_comm]

/-- Opposite orientations are indistinguishable to the old code, so an
added readout factors exactly if and only if it is even. -/
theorem exact_migration (flip : X → X) (enc : X → C) (q : X → ℝ)
    (inv : ∀ x, flip (flip x) = x) (same : ∀ x, enc (flip x) = enc x)
    (fiber : ∀ x y, enc x = enc y → y = x ∨ y = flip x) :
    (∃ d : C → ℝ, ∀ x, d (enc x) = q x) ↔ ∀ x, q (flip x) = q x := by
  constructor
  · rintro ⟨d,hd⟩ x
    rw [← hd (flip x), same x, hd]
  · intro even
    refine ⟨avgDecoder flip enc q, fun x => ?_⟩
    rw [average_on_input flip enc q inv fiber, even]
    ring

/-- The attained pointwise error of midpoint decoding is half the
absolute orientation gap. -/
theorem exact_midpoint_error (flip : X → X) (enc : X → C) (q : X → ℝ)
    (inv : ∀ x, flip (flip x) = x)
    (fiber : ∀ x y, enc x = enc y → y = x ∨ y = flip x)
    (x : X) :
    |avgDecoder flip enc q (enc x) - q x| = |q x - q (flip x)|/2 := by
  rw [average_on_input flip enc q inv fiber,
    show (q x + q (flip x))/2 - q x = (q (flip x) - q x)/2 by ring,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm (q (flip x)) (q x)]

/-- Any decoder with one output for the common code must cover half the
gap on at least one of the indistinguishable orientations. -/
theorem necessary_radius (flip : X → X) (enc : X → C) (q : X → ℝ)
    (same : ∀ x, enc (flip x) = enc x) (d : C → ℝ) (ε : ℝ)
    (bound : ∀ x, |d (enc x) - q x| ≤ ε) (x : X) :
    |q x - q (flip x)| ≤ 2*ε := by
  have h0 := bound x
  have h1 := bound (flip x)
  rw [same x] at h1
  have ht : |q x - q (flip x)| ≤ |q x - d (enc x)| + |d (enc x) - q (flip x)| := by
    rw [show q x - q (flip x) = (q x - d (enc x)) + (d (enc x) - q (flip x)) by ring]
    exact abs_add _ _
  rw [abs_sub_comm (q x) (d (enc x))] at ht
  linarith

/-- Sharp minimax as an equivalent test for every uniform tolerance ε.
This also handles unbounded gaps, without postulating a finite supremum. -/
theorem sharp_tolerance (flip : X → X) (enc : X → C) (q : X → ℝ)
    (inv : ∀ x, flip (flip x) = x) (same : ∀ x, enc (flip x) = enc x)
    (fiber : ∀ x y, enc x = enc y → y = x ∨ y = flip x) (ε : ℝ) :
    (∃ d : C → ℝ, ∀ x, |d (enc x) - q x| ≤ ε) ↔
      ∀ x, |q x - q (flip x)| ≤ 2*ε := by
  constructor
  · rintro ⟨d,h⟩
    exact necessary_radius flip enc q same d ε h
  · intro h
    refine ⟨avgDecoder flip enc q, fun x => ?_⟩
    rw [exact_midpoint_error flip enc q inv fiber]
    linarith only [h x]

end GSD25.FiberMigration
