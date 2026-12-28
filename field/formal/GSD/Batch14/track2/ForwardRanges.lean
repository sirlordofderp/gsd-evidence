import Mathlib.Data.Set.Function

namespace GSD14.ForwardRanges
variable {W X Y : Type*} (a : W → X) (b : W → Y)

/-- The synchronization witnesses are words, not paired state names. -/
def Same := ∀ u v, a u = a v ↔ b u = b v

noncomputable def lift (s : Set.range a) : Set.range b :=
  ⟨b (Classical.choose s.property), Set.mem_range_self _⟩

theorem on_word (h : Same a b) (u : W) :
    (lift a b ⟨a u, Set.mem_range_self u⟩).val = b u :=
  (h _ u).mp (Classical.choose_spec (Set.mem_range_self (f := a) u))

theorem synchronized_iff : Same a b ↔
    ∃ e : Set.range a ≃ Set.range b, ∀ w, (e ⟨a w, Set.mem_range_self w⟩).val = b w := by
  constructor
  · intro h
    have h' : Same b a := fun u v => (h u v).symm
    let e : Set.range a ≃ Set.range b :=
      { toFun := lift a b, invFun := lift b a
        left_inv := by
          rintro ⟨_,w,rfl⟩
          have hb : lift a b ⟨a w, Set.mem_range_self w⟩ = ⟨b w, Set.mem_range_self w⟩ :=
            Subtype.ext (on_word a b h w)
          rw [hb]; exact Subtype.ext (on_word b a h' w)
        right_inv := by
          rintro ⟨_,w,rfl⟩
          have ha : lift b a ⟨b w, Set.mem_range_self w⟩ = ⟨a w, Set.mem_range_self w⟩ :=
            Subtype.ext (on_word b a h' w)
          rw [ha]; exact Subtype.ext (on_word a b h w) }
    exact ⟨e,on_word a b h⟩
  · rintro ⟨e,he⟩ u v
    let s : W → Set.range a := fun w => ⟨a w,Set.mem_range_self w⟩
    constructor
    · intro huv
      exact (he u).symm.trans ((congrArg (fun t => (e t).val) (show s u = s v from Subtype.ext huv)).trans (he v))
    · intro huv
      have hh : e (s u) = e (s v) := Subtype.ext ((he u).trans (huv.trans (he v).symm))
      exact congrArg Subtype.val (e.injective hh)

theorem respects_step (h : Same a b) (next : W → W) (tx : X → X) (ty : Y → Y)
    (hx : ∀ w, a (next w) = tx (a w)) (hy : ∀ w, b (next w) = ty (b w)) (w : W) :
    (lift a b ⟨tx (a w), ⟨next w,hx w⟩⟩).val =
      ty (lift a b ⟨a w, Set.mem_range_self w⟩).val := by
  have hh : (⟨tx (a w), ⟨next w,hx w⟩⟩ : Set.range a) = ⟨a (next w), Set.mem_range_self _⟩ := Subtype.ext (hx w).symm
  rw [hh,on_word a b h (next w), on_word a b h w, hy]

end GSD14.ForwardRanges
