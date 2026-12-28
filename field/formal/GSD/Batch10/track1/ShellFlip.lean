import Mathlib.Tactic

namespace GSD10.ShellFlip

def hits (a n : Nat) (t : Bool) (w : Nat) : Bool :=
  if t then decide (w = n-a) else decide (w = a)

theorem weight_flip (a n w : Nat) (ha : a ≤ n) (hw : w ≤ n) (t : Bool) :
    hits a n (!t) (n-w) = hits a n t w := by
  cases t <;> simp [hits] <;> omega

theorem balanced_pair (a n w : Nat) (ha : a ≤ n) (hw : w ≤ n) (t : Bool) :
    xor (!t) (hits a n (!t) (n-w)) = !(xor t (hits a n t w)) := by
  rw [weight_flip a n w ha hw]
  cases t <;> cases hits a n _ w <;> rfl

def reverseBlock (p : Bool × (Fin n → Bool)) := (!p.1, fun i => !(p.2 i))

theorem involution (p : Bool × (Fin n → Bool)) : reverseBlock (reverseBlock p) = p := by
  rcases p with ⟨t,z⟩; simp [reverseBlock]

def weight (z : Fin n → Bool) := (Finset.univ.filter (fun i => z i = true)).card

theorem complement_weight (z : Fin n → Bool) : weight (fun i => !(z i)) = n - weight z := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun i => z i = true)
  have he : (Finset.univ.filter (fun i => Bool.not (z i) = true)) =
      (Finset.univ.filter (fun i => ¬(z i = true))) := by
    ext i; cases hz : z i <;> simp [hz]
  unfold weight
  change (Finset.univ.filter (fun i => Bool.not (z i) = true)).card = _
  rw [he]
  exact Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using h)

theorem flips_observable (a n : Nat) (ha : a ≤ n) (t : Bool) (z : Fin n → Bool) :
    xor (!t) (hits a n (!t) (weight (fun i => !(z i)))) = !(xor t (hits a n t (weight z))) := by
  rw [complement_weight]; apply balanced_pair a n _ ha
  simpa [weight] using (Finset.card_filter_le (s := Finset.univ) (p := fun i => z i = true))

end GSD10.ShellFlip
