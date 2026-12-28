import Mathlib.Data.Fintype.Card

namespace GSD17.CompleteSideSupport

-- When all prefix/suffix pairs are admitted, preserving the optimal equality
-- decision is equivalent to retaining an injective code for the original word.
theorem all_pairs_iff {W L : Type} (e : W → L) :
    (∃ d : L → W → Prop, ∀ u v, d (e u) v ↔ u = v) ↔ Function.Injective e := by
  constructor
  · rintro ⟨d, h⟩ u v he
    have hv := (h v v).mpr rfl
    rw [← he] at hv
    exact (h u v).mp hv
  · intro h
    exact ⟨fun l v => l = e v, fun u v => ⟨fun he => h he, congrArg e⟩⟩

theorem full_support_card {W L : Type} [Fintype W] [Fintype L]
    (e : W → L) (d : L → W → Prop) (h : ∀ u v, d (e u) v ↔ u = v) :
    Fintype.card W ≤ Fintype.card L :=
  Fintype.card_le_of_injective e ((all_pairs_iff e).mp ⟨d,h⟩)

end GSD17.CompleteSideSupport
