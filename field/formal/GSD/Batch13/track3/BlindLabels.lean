import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GSD.B13.Development.Blind

theorem ambiguous_pair {X Y : Type*} [Fintype X] [Fintype Y]
    (h : Fintype.card Y < Fintype.card X) (enc : X → Y) :
    ∃ u v : X, u ≠ v ∧ enc u = enc v := by
  classical
  by_contra hf
  have hi : Function.Injective enc := by
    intro u v huv
    by_contra hn
    exact hf ⟨u,v,hn,huv⟩
  exact (not_le_of_lt h) (Fintype.card_le_of_injective enc hi)

theorem same_context_no_safe_answer {X Y R : Type*} {u v : X} (hne : u ≠ v)
    (enc : X → Y) (c : R) (dec : R → Y → Option X) (hcollision : enc u = enc v)
    (hsu : ∀ z, dec c (enc u) = some z → z = u)
    (hsv : ∀ z, dec c (enc v) = some z → z = v) :
    dec c (enc u) = none ∧ dec c (enc v) = none := by
  cases he : dec c (enc u) with
  | none => exact ⟨rfl, hcollision ▸ he⟩
  | some z =>
    exact False.elim (hne ((hsu z he).symm.trans (hsv z (hcollision ▸ he))))

theorem collision_exchange (a b : ℤ) :
    a*(a-1)+b*(b-1)-((a-1)*(a-2)+(b+1)*b)=2*(a-b-1) := by ring

end GSD.B13.Development.Blind
