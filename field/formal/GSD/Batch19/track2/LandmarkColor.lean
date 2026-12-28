import Mathlib.Tactic

namespace GSD19.LandmarkColor

variable {A C : Type*} [AddCommGroup A]

-- Two roles compete for one label precisely when they can generate the same chart.
theorem same_chart_iff_difference (D : Set A) (r t : A) :
    (∃ s ∈ D, ∃ u ∈ D, r - s = t - u) ↔
    (∃ s ∈ D, ∃ u ∈ D, r - t = s - u) := by
  constructor <;> rintro ⟨s, hs, u, hu, h⟩ <;> refine ⟨s, hs, u, hu, ?_⟩
  · calc
      r - t = (r-s)+s-t := by abel
      _ = s-u := by rw [h]; abel
  · calc
      r - s = (r-t)+t-s := by abel
      _ = t-u := by rw [h]; abel

-- The decoder is total even on unsupported labels/charts; output there is unconstrained.
theorem exact_iff_proper (D : Set A) (color : A → C) :
    (∃ decode : C → A → A, ∀ (r s : A), s ∈ D → decode (color r) (r - s) = r) ↔
    ∀ r t : A, r ≠ t → (∃ s ∈ D, ∃ u ∈ D, r - t = s - u) → color r ≠ color t := by
  classical
  constructor
  · rintro ⟨read, hread⟩ r t hrt conf hc
    obtain ⟨s, hs, u, hu, eqy⟩ := (same_chart_iff_difference D r t).mpr conf
    apply hrt
    calc
      r = read (color r) (r-s) := (hread r s hs).symm
      _ = read (color t) (t-u) := by rw [hc, eqy]
      _ = t := hread t u hu
  · intro proper
    let ok : C → A → A → Prop := fun c y r =>
      color r = c ∧ ∃ s ∈ D, r - s = y
    let read : C → A → A := fun c y =>
      if h : ∃ r, ok c y r then Classical.choose h else 0
    refine ⟨read, ?_⟩
    intro r s hs
    have ex : ∃ r', ok (color r) (r-s) r' := ⟨r,rfl,s,hs,rfl⟩
    have spec := Classical.choose_spec ex
    obtain ⟨hc, u, hu, eqy⟩ := spec
    change (if h : ∃ r', ok (color r) (r-s) r' then Classical.choose h else 0) = r
    rw [dif_pos ex]
    by_contra ne
    exact (proper _ _ ne ((same_chart_iff_difference D _ _).mp ⟨u,hu,s,hs,eqy⟩)) hc

theorem before_chart_requires_injection (color : A → C) (read : C → A)
    (h : ∀ r, read (color r) = r) : Function.Injective color :=
  fun r t e => (h r).symm.trans ((congrArg read e).trans (h t))

end GSD19.LandmarkColor
