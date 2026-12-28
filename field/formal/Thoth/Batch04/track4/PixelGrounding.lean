import Lean

/- C034. At one pixel, an assignment is an on-set of atoms. Trusted positive
   rows must be hit, and all on-atoms must be allowed by the negative rows. -/
namespace CSC04.PixelGrounding
variable {A I : Type}
abbrev Pred (A : Type) := A → Prop
def Hit (M T : Pred A) := ∃ a, M a ∧ T a
def Valid (allowed : Pred A) (rows : I → Pred A) (M : Pred A) :=
  (∀ a, M a → allowed a) ∧ ∀ i, Hit M (rows i)
theorem feasible_iff (L : Pred A) (R : I → Pred A) :
    (∃ M, Valid L R M) ↔ ∀ i, Hit L (R i) := by
  constructor
  · rintro ⟨M,h⟩ i; obtain ⟨a,ha,hr⟩ := h.2 i; exact ⟨a,h.1 a ha,hr⟩
  · intro h; exact ⟨L,fun _ hx => hx,h⟩
theorem forced_off (L T : Pred A) (R : I → Pred A) (h : ∀ i, Hit L (R i)) :
    (∀ M, Valid L R M → ¬ Hit M T) ↔ ¬ Hit L T := by
  constructor
  · intro hf; exact hf L ⟨fun _ hx => hx,h⟩
  · rintro hn M hm ⟨a,ha,ht⟩; exact hn ⟨a,hm.1 a ha,ht⟩
theorem forced_on (L T : Pred A) (R : I → Pred A) :
    (∀ M, Valid L R M → Hit M T) ↔ ∃ i, ∀ a, L a → R i a → T a := by
  constructor
  · intro hf; apply Classical.byContradiction; intro no
    let M : Pred A := fun a => L a ∧ ¬ T a
    have hm : Valid L R M := by
      refine ⟨fun _ h => h.1, ?_⟩
      intro i; apply Classical.byContradiction; intro bad
      exact no ⟨i, fun a hl hr => Classical.byContradiction
        (fun hn => bad ⟨a,⟨hl,hn⟩,hr⟩)⟩
    obtain ⟨a,ha,ht⟩ := hf M hm; exact ha.2 ht
  · rintro ⟨i,hi⟩ M hm; obtain ⟨a,ha,hr⟩ := hm.2 i
    exact ⟨a,ha,hi a (hm.1 a ha) hr⟩
end CSC04.PixelGrounding
