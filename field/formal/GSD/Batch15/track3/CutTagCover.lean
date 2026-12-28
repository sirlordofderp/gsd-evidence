import Mathlib.Data.Fintype.Card
namespace GSD.B15.CutTagCover
variable {X Y T I : Type*}
-- The calibrated cut is represented by an equality of its two syndrome labels;
-- any fixed affine offset has already been incorporated in the right map.
def feasible (a : X → T) (b : Y → T) (t : T) : Prop :=
  (∃ x, a x = t) ∧ (∃ y, b y = t)

theorem fiber_cover (a : X → T) (b : Y → T) (x : X) (y : Y) :
   a x = b y ↔ ∃ t, feasible a b t ∧ a x = t ∧ b y = t := by
  constructor
  · intro h; exact ⟨a x, ⟨⟨x,rfl⟩,⟨y,h.symm⟩⟩, rfl,h.symm⟩
  · rintro ⟨_,_,hx,hy⟩; exact hx.trans hy.symm

theorem rectangle_pins_label (a : X → T) (b : Y → T) (L : X → Prop) (R : Y → Prop)
    (sound : ∀ x y, L x → R y → a x = b y)
    (x₀ : X) (y₀ : Y) (hx₀ : L x₀) (hy₀ : R y₀) :
    (∀ x, L x → a x = a x₀) ∧ (∀ y, R y → b y = a x₀) := by
  exact ⟨fun x hx => (sound x y₀ hx hy₀).trans (sound x₀ y₀ hx₀ hy₀).symm,
    fun y hy => (sound x₀ y hx₀ hy).symm⟩

theorem tag_count_lower (a : X → T) (b : Y → T) (L : I → X → Prop) (R : I → Y → Prop)
    (sound : ∀ i x y, L i x → R i y → a x = b y)
    (cover : ∀ x y, a x = b y → ∃ i, L i x ∧ R i y)
    [Fintype {t // feasible a b t}] [Fintype I] :
    Fintype.card {t // feasible a b t} ≤ Fintype.card I := by
  classical
  let x (t : {t // feasible a b t}) := Classical.choose t.property.1
  let y (t : {t // feasible a b t}) := Classical.choose t.property.2
  have hx (t : {t // feasible a b t}) : a (x t) = t.val := Classical.choose_spec t.property.1
  have hy (t : {t // feasible a b t}) : b (y t) = t.val := Classical.choose_spec t.property.2
  have h (t : {t // feasible a b t}) := cover (x t) (y t) ((hx t).trans (hy t).symm)
  let i (t : {t // feasible a b t}) := Classical.choose (h t)
  apply Fintype.card_le_of_injective i
  intro t u e
  have lt : L (i t) (x t) := (Classical.choose_spec (h t)).1
  have ru : R (i u) (y u) := (Classical.choose_spec (h u)).2
  rw [e] at lt
  exact Subtype.ext ((hx t).symm.trans ((sound (i u) (x t) (y u) lt ru).trans (hy u)))
end GSD.B15.CutTagCover
