import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace GSD.B18.Address
-- A fixed schedule identifies the selected payload if equal read coordinates
-- always imply equal answers. Arbitrary total laws; no missing-world prior.
def Determines {I : Type} (address : I → Prop) (payload : (I → Bool) → Prop) : Prop :=
  ∀ (x y : I → Bool) (p q : (I → Bool) → Bool),
    (∀ i, address i → x i = y i) →
    (∀ j, payload j → p j = q j) → p x = q y

theorem needs_payload {I : Type} {a : I → Prop} {d : (I → Bool) → Prop}
    (h : Determines a d) (j : I → Bool) : d j := by
  classical
  by_contra hj
  have t := h j j (fun _ => false) (fun z => decide (z = j))
    (fun _ _ => rfl) (by
      intro z hz
      have hne : z ≠ j := fun eq => hj (eq ▸ hz)
      simp [hne])
  simp at t

theorem needs_address {I : Type} {a : I → Prop} {d : (I → Bool) → Prop}
    (h : Determines a d) (i : I) : a i := by
  classical
  by_contra hi
  have t := h (fun _ => false) (fun z => decide (z = i)) (fun x => x i) (fun x => x i)
    (by
      intro z hz
      have hne : z ≠ i := fun eq => hi (eq ▸ hz)
      simp [hne]) (fun _ _ => rfl)
  simp at t

theorem fixed_schedule_iff {I : Type} (a : I → Prop) (d : (I → Bool) → Prop) :
    Determines a d ↔ (∀ i, a i) ∧ (∀ j, d j) := by
  constructor
  · exact fun h => ⟨needs_address h, needs_payload h⟩
  · rintro ⟨ha, hd⟩ x y p q hxy hpq
    have he : x = y := funext fun i => hxy i (ha i)
    subst y
    exact hpq x (hd x)

theorem number_of_coordinates (h : ℕ) :
    Fintype.card (Fin h ⊕ (Fin h → Bool)) = h + 2 ^ h := by simp
end GSD.B18.Address
