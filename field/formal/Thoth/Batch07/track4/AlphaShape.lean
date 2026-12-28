import Mathlib.Tactic
import Mathlib.Data.Fintype.Sum
namespace CSC07.Shape
variable {I A B : Type} (a : I → A) (b : I → B)
def Same := ∀ i j, a i = a j ↔ b i = b j
private noncomputable def pick (w : I → A) (u : Set.range w) : I := u.2.choose
private theorem pick_spec (w : I → A) (u : Set.range w) : w (pick w u) = u.1 :=
  u.2.choose_spec
private noncomputable def move (w : I → A) (v : I → B) (u : Set.range w) : Set.range v :=
  ⟨v (pick w u), ⟨_,rfl⟩⟩
private theorem undo (h : Same a b) (u : Set.range a) : move b a (move a b u) = u := by
  apply Subtype.ext
  have g := pick_spec b (move a b u)
  change b _ = b _ at g
  exact ((h _ _).mpr g).trans (pick_spec a u)
private noncomputable def used (h : Same a b) : Set.range a ≃ Set.range b :=
  ⟨move a b,move b a,undo a b h,undo b a (fun i j => (h i j).symm)⟩

theorem alpha_iff [Fintype A] [Fintype B] (k : Fintype.card A = Fintype.card B)
    (sa sb : I → Bool) :
    (∃ e : A ≃ B, (∀ i, e (a i) = b i) ∧ sa = sb) ↔ Same a b ∧ sa = sb := by
  classical
  constructor
  · rintro ⟨e,he,hs⟩
    refine ⟨fun i j => ?_,hs⟩
    rw [←he i, ←he j, e.injective.eq_iff]
  · rintro ⟨h,hs⟩
    let e := used a b h
    have ca := Fintype.card_congr (Equiv.Set.sumCompl (Set.range a))
    have cb := Fintype.card_congr (Equiv.Set.sumCompl (Set.range b))
    rw [Fintype.card_sum] at ca cb
    have cc := Fintype.card_congr e
    have hrest : Fintype.card ((Set.range a)ᶜ : Set A) = Fintype.card ((Set.range b)ᶜ : Set B) := by omega
    let ext := (Equiv.Set.compl e).symm (Fintype.equivOfCardEq hrest)
    refine ⟨ext.val,fun i => ?_,hs⟩
    let u : Set.range a := ⟨a i,⟨i,rfl⟩⟩
    exact (ext.prop u).trans ((h _ i).mp (pick_spec a u))
end CSC07.Shape
