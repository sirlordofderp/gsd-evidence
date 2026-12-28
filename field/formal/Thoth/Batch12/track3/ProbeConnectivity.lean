import Mathlib.Logic.Basic

namespace GSD.B12.Development.Probes

variable {V : Type*}
inductive Connected (E : V → V → Prop) : V → V → Prop where
  | refl (u : V) : Connected E u u
  | edge {u v} : E u v → Connected E u v
  | symm {u v} : Connected E u v → Connected E v u
  | trans {u v w} : Connected E u v → Connected E v w → Connected E u w

theorem labels_propagate {E : V → V → Prop} {L : Type*} (f : V → L)
    (h : ∀ i j, E i j → f i = f j) {u v} (p : Connected E u v) : f u = f v := by
  induction p with
  | refl => rfl
  | edge e => exact h _ _ e
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

theorem separating_bit_iff {E : V → V → Prop} (u v : V) :
    (∃ f : V → Bool, (∀ i j, E i j → f i = f j) ∧ f u ≠ f v) ↔ ¬ Connected E u v := by
  classical
  constructor
  · rintro ⟨f,h,ne⟩ path
    exact ne (labels_propagate f h path)
  · intro hn
    refine ⟨fun i => decide (Connected E u i), ?_, ?_⟩
    · intro i j ij
      have h : Connected E u i ↔ Connected E u j :=
        ⟨fun x => .trans x (.edge ij), fun y => .trans y (.symm (.edge ij))⟩
      simp only [h]
    · simp [Connected.refl, hn]

theorem all_legal_edges_identified_iff (E T : V → V → Prop) :
    (∀ f : V → Bool, (∀ i j, E i j → f i = f j) → ∀ i j, T i j → f i = f j)
      ↔ (∀ i j, T i j → Connected E i j) := by
  classical
  constructor
  · intro h i j t
    by_contra hn
    obtain ⟨f, agrees, diff⟩ := (separating_bit_iff i j).2 hn
    exact diff (h f agrees i j t)
  · intro h f agrees i j t
    exact labels_propagate f agrees (h i j t)

end GSD.B12.Development.Probes
