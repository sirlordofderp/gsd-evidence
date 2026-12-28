import Mathlib.Data.Fintype.Sum
import MathlibCoverPartitionGap
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

namespace UCFH.CoverPartitionGap

theorem pow_mid_add (m k : ℕ) (i : ZMod m) :
    pow (fun x : ZMod m => x+1) k (.mid i) = .mid (i + (k : ZMod m)) := by
  induction k with
  | zero => simp [pow]
  | succ k ih =>
    rw [pow,ih]
    simp [rotate, Nat.cast_succ, add_assoc]

theorem pow_even (m t : ℕ) :
    pow (fun x : ZMod m => x+1) (2*t) .lo = .lo ∧
    pow (fun x : ZMod m => x+1) (2*t) .hi = .hi := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ]
    exact ⟨by rw [pow,pow,ih.1]; rfl, by rw [pow,pow,ih.2]; rfl⟩

theorem pow_odd (m t : ℕ) :
    pow (fun x : ZMod m => x+1) (2*t+1) .lo = .hi ∧
    pow (fun x : ZMod m => x+1) (2*t+1) .hi = .lo := by
  obtain ⟨h₀,h₁⟩ := pow_even m t
  exact ⟨by rw [pow,h₀]; rfl, by rw [pow,h₁]; rfl⟩

theorem odd_cycle_canonical {S : Type} (h : ℕ) (enc : Raw (ZMod (2*h+1)) → S)
    (sep : enc .lo ≠ enc .hi)
    (gr : ∀ x y, enc x = enc y →
      enc (rotate (fun z : ZMod (2*h+1) => z+1) x) =
      enc (rotate (fun z : ZMod (2*h+1) => z+1) y))
    (rr : ∀ x y, enc x = enc y → enc (reset 0 x) = enc (reset 0 y)) :
    Function.Injective enc := by
  let m := 2*h+1
  letI : NeZero m := ⟨Nat.succ_ne_zero _⟩
  apply canonical_injective (fun z : ZMod m => z+1) 0 enc sep gr rr
  · intro i
    refine ⟨m, ?_, (pow_odd m h).1, (pow_odd m h).2⟩
    rw [pow_mid_add, ZMod.natCast_self, add_zero]
  · intro i j hij
    let k : ℕ := (-i).val
    have hk : (k : ZMod m) = -i := ZMod.natCast_zmod_val _
    refine ⟨k, j-i, ?_, ?_, ?_⟩
    · rw [pow_mid_add, hk, add_right_neg]
    · rw [pow_mid_add, hk, sub_eq_add_neg]
    · intro hz
      exact hij (sub_eq_zero.mp hz).symm

def rawEquiv (I : Type) : Raw I ≃ Bool ⊕ I where
  toFun
    | .lo => Sum.inl false
    | .hi => Sum.inl true
    | .mid i => Sum.inr i
  invFun
    | Sum.inl false => .lo
    | Sum.inl true => .hi
    | Sum.inr i => .mid i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (b|i)
    · cases b <;> rfl
    · rfl

theorem canonical_alphabet_lower {I S : Type} [Fintype I] [Fintype S]
    (enc : Raw I → S) (inj : Function.Injective enc) : 2 + Fintype.card I ≤ Fintype.card S := by
  have hi : Function.Injective (fun t => enc ((rawEquiv I).symm t)) :=
    inj.comp (rawEquiv I).symm.injective
  simpa [Fintype.card_sum] using Fintype.card_le_of_injective _ hi

#print axioms pow_mid_add
#print axioms pow_even
#print axioms pow_odd
#print axioms odd_cycle_canonical
#print axioms canonical_alphabet_lower

end UCFH.CoverPartitionGap
