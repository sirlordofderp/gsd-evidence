import Mathlib.Tactic

namespace Thoth10.AnonymousIdentity

def Same {S X Y : Type*} (a : S → X) (b : S → Y) : Prop :=
  ∀ i j, a i = a j ↔ b i = b j

noncomputable def transfer {S X Y : Type*} (a : S → X) (b : S → Y) :
    Set.range a → Set.range b := fun x => ⟨b x.property.choose, x.property.choose, rfl⟩

theorem transfer_at {S X Y : Type*} (a : S → X) (b : S → Y) (h : Same a b) (i : S) :
    (transfer a b ⟨a i, i, rfl⟩).val = b i :=
  (h _ i).mp (Exists.choose_spec (show ∃ j, a j = a i from ⟨i,rfl⟩))

theorem inverse {S A B : Type*} (f : S → A) (g : S → B) (hfg : Same f g) (hgf : Same g f) :
    Function.LeftInverse (transfer g f) (transfer f g) := by
  rintro ⟨_,i,rfl⟩
  have q : transfer f g ⟨f i,i,rfl⟩ = ⟨g i,i,rfl⟩ := Subtype.ext (transfer_at f g hfg i)
  rw [q]; exact Subtype.ext (transfer_at g f hgf i)

/-- Exact classification by equality partition, with no arbitrary unused labels. -/
theorem same_iff_rename {S X Y : Type*} (a : S → X) (b : S → Y) :
    Same a b ↔ ∃ e : Set.range a ≃ Set.range b,
      ∀ i, (e ⟨a i, i, rfl⟩).val = b i := by
  constructor
  · intro h
    have h' : Same b a := fun i j => (h i j).symm
    exact ⟨⟨transfer a b,transfer b a,inverse a b h h',inverse b a h' h⟩,transfer_at a b h⟩
  · rintro ⟨e,he⟩ i j
    rw [← he i, ← he j]
    exact ⟨fun h => congrArg Subtype.val (congrArg e (Subtype.ext h)),fun h =>
      congrArg Subtype.val (e.injective (Subtype.ext h))⟩
end Thoth10.AnonymousIdentity
