import MathlibANFLowWeight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

namespace UCFH.ANFQueryOptimal

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFLowWeight

abbrev MaskLE (n d : Nat) := {m : Cube n // weight n m ≤ d}

def coefficientsFrom : (n : Nat) → (Cube n → ZMod 2) → Coeffs n
  | 0, f => f ()
  | n + 1, f =>
    (coefficientsFrom n (fun m => f (false,m)),
      coefficientsFrom n (fun m => f (true,m)))

theorem coefficient_from (n : Nat) (f : Cube n → ZMod 2) (m : Cube n) :
    coefficient n (coefficientsFrom n f) m = f m := by
  induction n with
  | zero =>
    cases m
    rfl
  | succ n ih =>
    rcases m with ⟨b, m⟩
    cases b with
    | false => exact ih (fun j => f (false,j)) m
    | true => exact ih (fun j => f (true,j)) m

abbrev Promised (n d : Nat) :=
  {f : Cube n → ZMod 2 // DegreeBound n d (compile n f)}

def zeroExtend (n d : Nat) (a : MaskLE n d → ZMod 2) (m : Cube n) : ZMod 2 :=
  if h : weight n m ≤ d then a ⟨m,h⟩ else 0

def realize (n d : Nat) (a : MaskLE n d → ZMod 2) : Promised n d :=
  ⟨eval n (coefficientsFrom n (zeroExtend n d a)), by
    rw [compile_eval]
    intro m hm
    rw [coefficient_from]
    simp [zeroExtend, Nat.not_le_of_lt hm]⟩

def freeCoefficients (n d : Nat) (f : Promised n d) (m : MaskLE n d) : ZMod 2 :=
  coefficient n (compile n f.val) m.val

theorem free_realize (n d : Nat) (a : MaskLE n d → ZMod 2) :
    freeCoefficients n d (realize n d a) = a := by
  funext m
  change coefficient n
    (compile n (eval n (coefficientsFrom n (zeroExtend n d a)))) m.val = a m
  rw [compile_eval, coefficient_from]
  simp [zeroExtend, m.property]

theorem realize_free (n d : Nat) (f : Promised n d) :
    realize n d (freeCoefficients n d f) = f := by
  apply Subtype.ext
  change eval n (coefficientsFrom n (zeroExtend n d (freeCoefficients n d f))) = f.val
  have h : coefficientsFrom n (zeroExtend n d (freeCoefficients n d f)) =
      compile n f.val := by
    apply coefficients_ext n
    intro m
    rw [coefficient_from]
    by_cases hm : weight n m ≤ d
    · simp [zeroExtend, hm, freeCoefficients]
    · have hz := f.property m (Nat.lt_of_not_ge hm)
      simp [zeroExtend, hm, hz]
  rw [h]
  exact funext (eval_compile n f.val)

def freeEquiv (n d : Nat) : Promised n d ≃ (MaskLE n d → ZMod 2) where
  toFun := freeCoefficients n d
  invFun := realize n d
  left_inv := realize_free n d
  right_inv := free_realize n d

def samples (n d : Nat) (f : Promised n d) : MaskLE n d → ZMod 2 :=
  fun m => f.val m.val

theorem samples_injective (n d : Nat) : Function.Injective (samples n d) := by
  intro f g h
  apply Subtype.ext
  exact low_weight_identifies n d f.val g.val f.property g.property
    (fun m hm => congrFun h ⟨m,hm⟩)

theorem two_pow_order {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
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

theorem fixed_answer_lower (n d b : Nat) [Fintype (MaskLE n d)]
    (answers : Promised n d → (Fin b → ZMod 2))
    (recover : (Fin b → ZMod 2) → Promised n d)
    (h : ∀ f, recover (answers f) = f) :
    Fintype.card (MaskLE n d) ≤ b := by
  classical
  apply two_pow_order
  have hinj : Function.Injective (fun a : MaskLE n d → ZMod 2 => answers (realize n d a)) := by
    intro a a' he
    have he' : realize n d a = realize n d a' := by
      simpa only [h] using congrArg recover he
    simpa only [free_realize] using congrArg (freeCoefficients n d) he'
  have hc := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun, ZMod.card] using hc

#print axioms coefficient_from
#print axioms freeEquiv
#print axioms samples_injective
#print axioms fixed_answer_lower

end UCFH.ANFQueryOptimal
