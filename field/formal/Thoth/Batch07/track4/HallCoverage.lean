import Mathlib.Tactic
namespace CSC07.Matching
open Classical
attribute [local instance] Classical.propDecidable
variable {A B : Type} [Fintype A] [Fintype B]
/-- Admitted total one-to-one matches, with no completeness assumption about physical sources. -/
def Fits (E : A → B → Prop) (m : A ≃ B) := ∀ a, E a (m a)
def forced (E mark : A → B → Prop) :=
  (∃ m : A ≃ B, Fits E m) ∧ ∀ m, Fits E m → ∃ a, mark a (m a)
theorem positive_iff (E mark : A → B → Prop) (feasible : ∃ m, Fits E m) :
    forced E mark ↔ ¬ ∃ m, Fits (fun a b => E a b ∧ ¬mark a b) m := by
  classical
  constructor
  · rintro ⟨_,h⟩ ⟨m,hm⟩
    obtain ⟨a,ha⟩ := h m (fun a => (hm a).1)
    exact (hm a).2 ha
  · intro h
    refine ⟨feasible, fun m hm => ?_⟩
    by_contra hn
    exact h ⟨m,fun a => ⟨hm a,fun k => hn ⟨a,k⟩⟩⟩
/-- Every neighbor set covering the unmarked partners gives the lower bound, even if
larger than the exact unmarked neighborhood. Does not assume an optimal matching. -/
theorem hall_lower [DecidableEq B] (E mark : A → B → Prop)
    (m : A ≃ B) (ok : Fits E m) (W : Finset A) (N : Finset B)
    (neighbors : ∀ a ∈ W, ∀ b, E a b → ¬mark a b → b ∈ N) :
    W.card - N.card ≤ ((Finset.univ : Finset A).filter (fun (a : A) => mark a (m a))).card := by
  classical
  let u := W.filter (fun a => ¬mark a (m a))
  have sub : u.image (fun a => m a) ⊆ N := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact neighbors a (Finset.mem_filter.mp ha).1 _ (ok a) (Finset.mem_filter.mp ha).2
  have ub := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ m.injective] at ub
  have parts := Finset.filter_card_add_filter_neg_card_eq_card (s:=W) (fun a => mark a (m a))
  have sb : W.filter (fun a => mark a (m a)) ⊆ Finset.univ.filter (fun a => mark a (m a)) := by
    exact Finset.filter_subset_filter _ (Finset.subset_univ _)
  have := Finset.card_le_card sb
  dsimp [u] at ub
  omega
end CSC07.Matching
