import Mathlib.Tactic
namespace GSD17.ShiftSideColor

-- The identity queries together with admitted long-world pairs form the domain.
def Correct {W L : Type} (long : W → W → Prop) (enc : W → L)
    (test : L → W → Prop) : Prop :=
  ∀ u v, u = v ∨ long u v → (test (enc u) v ↔ u = v)

def Proper {W L : Type} (long : W → W → Prop) (enc : W → L) : Prop :=
  ∀ u v, long u v → u ≠ v → enc u ≠ enc v

theorem cache_iff_coloring {W L : Type} (long : W → W → Prop) (enc : W → L) :
    (∃ test, Correct long enc test) ↔ Proper long enc := by
  constructor
  · rintro ⟨test, ht⟩ u v huv hne he
    have h := (ht v v (Or.inl rfl)).mpr rfl
    rw [← he] at h
    exact hne ((ht u v (Or.inr huv)).mp h)
  · intro hp
    refine ⟨fun l v => l = enc v, ?_⟩
    intro u v hadm
    constructor
    · intro he
      rcases hadm with eq | h
      · exact eq
      · by_contra hn
        exact hp u v h hn he
    · intro he
      rw [he]

end GSD17.ShiftSideColor
