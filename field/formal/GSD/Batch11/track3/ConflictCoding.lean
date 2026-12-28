import Mathlib.Tactic

namespace GSD11.ConflictCoding

theorem fiber_center {X : Type*} (S : Finset X) (g : X → ℚ) (e : ℚ)
    (h : ∀ x ∈ S, ∀ y ∈ S, g x - g y ≤ 2 * e) :
    ∃ d : ℚ, ∀ x ∈ S, |g x - d| ≤ e := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha,hmax⟩ := S.exists_max_image g hn
    refine ⟨g a - e, ?_⟩
    intro x hx
    have h1 := h a ha x hx
    have h2 := hmax x hx
    rw [abs_le]; constructor <;> linarith
  · exact ⟨0, fun x hx => False.elim (hn ⟨x,hx⟩)⟩

theorem coloring_iff_decoder {X J C : Type*} [Fintype X]
    (enc : X → C) (g : J → X → ℚ) (e : J → ℚ) :
    (∀ x y, enc x = enc y → ∀ j, g j x - g j y ≤ 2 * e j) ↔
    ∃ dec : C → J → ℚ, ∀ x j, |g j x - dec (enc x) j| ≤ e j := by
  classical
  constructor
  · intro h
    let S := fun c : C => Finset.univ.filter (fun x => enc x = c)
    have ih (c : C) (j : J) : ∃ d : ℚ, ∀ x ∈ S c, |g j x - d| ≤ e j := by
      apply fiber_center; intro x hx y hy
      exact h x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) j
    refine ⟨fun c j => (ih c j).choose,fun x j => (ih (enc x) j).choose_spec x ?_⟩
    simp [S]
  · rintro ⟨dec,hd⟩ x y hxy j
    have h1 := (abs_le.mp (hd x j)).2
    have h2 := (abs_le.mp (hd y j)).1
    rw [hxy] at h1
    linarith

end GSD11.ConflictCoding
