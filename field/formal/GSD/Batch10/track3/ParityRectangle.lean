import Mathlib.Tactic

namespace GSD10.ParityRectangle

open scoped BigOperators
/-- A coordinate product support entirely at one parity cannot contain two points. -/
theorem box_singleton {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Set (ZMod 2)) (c : ZMod 2)
    (fixed : ∀ z : I → ZMod 2, (∀ i, z i ∈ A i) → ∑ i, z i = c)
    {x y : I → ZMod 2} (hx : ∀ i, x i ∈ A i) (hy : ∀ i, y i ∈ A i) : x = y := by
  funext i
  have has (v : ZMod 2) (hv : v ∈ A i) : (∑ j, Function.update x i v j) = c := by
    apply fixed
    intro j
    by_cases h : j = i
    · subst j; simpa using hv
    · simpa [Function.update, h] using hx j
  have eq := (has (x i) (hx i)).trans (has (y i) (hy i)).symm
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sum_update_of_mem (Finset.mem_univ i)] at eq
  exact add_right_cancel eq

/-- A tag assignment covering the parity fibre by such boxes must be injective. -/
theorem tag_injective {I T : Type*} [Fintype I] [DecidableEq I]
    (A : T → I → Set (ZMod 2)) (c : ZMod 2)
    (fixed : ∀ t (z : I → ZMod 2), (∀ i, z i ∈ A t i) → ∑ i, z i = c)
    (tag : {x : I → ZMod 2 // ∑ i, x i = c} → T)
    (covers : ∀ x i, x.val i ∈ A (tag x) i) : Function.Injective tag := by
  intro x y h; apply Subtype.ext
  apply box_singleton (A (tag y)) c (fixed _)
  · rw [← h]; exact covers x
  · exact covers y
/-- Choose the last coordinate as the parity check; the tail is free. -/
def packed {I : Type*} [Fintype I] (c : ZMod 2) (v : I → ZMod 2) :
    {x : Option I → ZMod 2 // ∑ i, x i = c} :=
  ⟨fun i => Option.elim i (c - ∑ j, v j) v, by rw [Fintype.sum_option]; exact sub_add_cancel _ _⟩

theorem packed_injective {I : Type*} [Fintype I] (c : ZMod 2) : Function.Injective (packed (I := I) c) := by
  intro x y h; funext i
  exact congrArg (fun p : {z : Option I → ZMod 2 // ∑ i, z i = c} => p.val (some i)) h

theorem tag_count {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (A : T → Option I → Set (ZMod 2)) (c : ZMod 2)
    (fixed : ∀ t (z : Option I → ZMod 2), (∀ i, z i ∈ A t i) → ∑ i, z i = c)
    (tag : {x : Option I → ZMod 2 // ∑ i, x i = c} → T)
    (covers : ∀ x i, x.val i ∈ A (tag x) i) : 2 ^ Fintype.card I ≤ Fintype.card T := by
  have h := Fintype.card_le_of_injective (tag ∘ packed c)
    ((tag_injective A c fixed tag covers).comp (packed_injective c))
  simpa [Fintype.card_fun, ZMod.card] using h

end GSD10.ParityRectangle
