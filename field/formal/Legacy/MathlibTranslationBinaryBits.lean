import MathlibTranslationStateCount

namespace UCFH.TranslationBinaryBits

open UCFH.ZModPeriod UCFH.TranslationMinimum UCFH.TranslationCardinality UCFH.TranslationStateCount

variable {V H : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable [FiniteDimensional (ZMod 2) V]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable abbrev width (f : V → H) : Nat :=
  FiniteDimensional.finrank (ZMod 2) (AlgebraicState (p := 2) f)

abbrev Bits (b : Nat) := Fin b → ZMod 2

theorem two_pow_exp_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact Nat.le_refl _
    | succ a =>
      have hp : 0 < (2 : Nat) ^ a := pow_pos (by decide) _
      rw [pow_succ, pow_zero] at h
      omega
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      rw [pow_succ, pow_succ] at h
      have hp : (2 : Nat) ^ a ≤ 2 ^ b := by omega
      exact Nat.succ_le_succ (ih hp)

theorem bits_lower_bound (f : V → H) (b : Nat)
    (code : V → Bits b) (step : V → Bits b → Bits b) (readC : Bits b → H)
    (hs : ∀ x v, step v (code x) = code (x + v))
    (hr : ∀ x, readC (code x) = f x) : width f ≤ b := by
  apply two_pow_exp_le
  have h := power_le_codes (p := 2) f code step readC hs hr
  simpa [Bits, Fintype.card_fun, ZMod.card] using h

noncomputable def bitCoordinates (f : V → H) : State f ≃ Bits (width f) :=
  stateCoordinates (p := 2) f

theorem bits_attained (f : V → H) :
    ∃ (code : V → Bits (width f)) (step : V → Bits (width f) → Bits (width f))
      (readC : Bits (width f) → H),
      (∀ x v, step v (code x) = code (x + v)) ∧
      (∀ x, readC (code x) = f x) := by
  let e := bitCoordinates f
  refine ⟨fun x => e (enc f x), fun v c => e (update f v (e.symm c)),
    fun c => read f (e.symm c), ?_, ?_⟩
  · intro x v
    change e (update f v (e.symm (e (enc f x)))) = e (enc f (x+v))
    rw [Equiv.symm_apply_apply, update_enc]
  · intro x
    change read f (e.symm (e (enc f x))) = f x
    rw [Equiv.symm_apply_apply, read_enc]

#print axioms bits_lower_bound
#print axioms bits_attained

end UCFH.TranslationBinaryBits
