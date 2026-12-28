import Mathlib.Logic.Basic

namespace GSD09.ViewConflict

variable {V X Z Y L : Type*} (ok : V → X → Z → Prop) (g : V → X → Z → Y)
def clash (u v : V) := ∃ (x y : X) (z : Z), ok u x z ∧ ok v y z ∧ g u x z ≠ g v y z

theorem decoding_iff [Nonempty Y] (encode : V → L) :
    (∃ decode : L → Z → Y, ∀ v x z, ok v x z → decode (encode v) z = g v x z) ↔
    ∀ u v, clash ok g u v → encode u ≠ encode v := by
  classical
  constructor
  · rintro ⟨dec,h⟩ u v ⟨x,y,z,hx,hy,hne⟩ he
    apply hne
    rw [← h u x z hx, ← h v y z hy, he]
  · intro h
    let P := fun (l : L) (z : Z) (y : Y) => ∃ (u : V) (x : X), encode u=l ∧ ok u x z ∧ g u x z=y
    let dec := fun (l : L) (z : Z) => if e : ∃ y, P l z y then e.choose else Classical.choice inferInstance
    refine ⟨dec,?_⟩
    intro v x z hx
    have e : ∃ y, P (encode v) z y := ⟨g v x z,v,x,rfl,hx,rfl⟩
    dsimp only [dec]
    rw [dif_pos e]
    obtain ⟨u,t,hu,ht,hy⟩ := e.choose_spec
    rw [← hy]
    by_contra hn
    exact h u v ⟨t,x,z,ht,hx,hn⟩ hu

theorem self_loop_blocks [Nonempty Y] (v : V) (hc : clash ok g v v) (f : V → L) :
    ¬∃ dec : L → Z → Y, ∀ u x z, ok u x z → dec (f u) z = g u x z := by
  intro hd
  exact (decoding_iff ok g f).mp hd v v hc rfl

end GSD09.ViewConflict
