import Mathlib.Data.Fintype.Card

namespace GSD5.Stem51

variable {X Q : Type} {Act : Q → Type}

/-- The owner selects the assay after a deterministic, no-reread record is made. -/
def Serves (ok : (x : X) → (q : Q) → Act q → Prop) (k : Nat) : Prop :=
  ∃ (save : X → Fin k) (read : Fin k → (q : Q) → Act q),
    ∀ x q, ok x q (read (save x) q)

def Covers (ok : (x : X) → (q : Q) → Act q → Prop) (k : Nat) : Prop :=
  ∃ (cards : Fin k → (q : Q) → Act q), ∀ x, ∃ i, ∀ q, ok x q (cards i q)

/-- All feasible label budgets coincide; hence minima coincide when attained. -/
theorem service_iff_cover (ok : (x : X) → (q : Q) → Act q → Prop) (k : Nat) :
    Serves ok k ↔ Covers ok k := by
  constructor
  · rintro ⟨s, d, h⟩
    exact ⟨d, fun x => ⟨s x, h x⟩⟩
  · rintro ⟨d,h⟩
    exact ⟨fun x => Classical.choose (h x), d, fun x => Classical.choose_spec (h x)⟩

/-- Three worlds/one assay. Every pair can be served with one shared response. -/
theorem three_pairwise : ∀ x y : Fin 3, ∃ a : Fin 3, a ≠ x ∧ a ≠ y := by decide

theorem three_not_one : ¬ Serves (Act := fun _ : Unit => Fin 3)
    (fun x _ a => a ≠ x) 1 := by
  intro hs
  obtain ⟨cards,h⟩ := (service_iff_cover _ _).mp hs
  let b := cards 0 ()
  obtain ⟨i, hi⟩ := h b
  have hiz : i = 0 := by omega
  exact hi () (by rw [hiz])

theorem three_two : Serves (Act := fun _ : Unit => Fin 3)
    (fun x _ a => a ≠ x) 2 := by
  apply (service_iff_cover _ _).mpr
  refine ⟨fun i _ => if i = 0 then 0 else 1, ?_⟩
  decide

end GSD5.Stem51
#print axioms GSD5.Stem51.service_iff_cover
#print axioms GSD5.Stem51.three_pairwise
#print axioms GSD5.Stem51.three_not_one
#print axioms GSD5.Stem51.three_two
