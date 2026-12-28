import Mathlib.Tactic
namespace GSD07.Alias
def run {S : Type} (s : S) (step : S → S) : ℕ → S
  | 0 => s
  | n+1 => step (run s step n)

/-- Trivial grade type Unit, terminal acceptance constant true at every state.
Every nonempty continuation budget union therefore contains its unit. -/
def budget {S : Type} (s : S) (step : S → S) (terminal : S → Bool)
    (n : ℕ) : Set Unit := fun _ => terminal (run s step n) = true

theorem two_live_normalized : (∀ n, budget () id (fun _ => true) n =
    budget false Bool.not (fun _ => true) n) ∧
    (∀ b, ∃ n, run false Bool.not n = b) ∧
    (∀ b n, () ∈ budget b Bool.not (fun _ => true) n) ∧
    (¬ Nonempty (Unit ≃ Bool)) := by
  refine ⟨fun _ => rfl, ?_, fun _ _ => rfl, ?_⟩
  · intro b; cases b
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rintro ⟨e⟩
    have := Fintype.card_congr e
    simp at this
end GSD07.Alias
