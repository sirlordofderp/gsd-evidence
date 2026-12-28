import Mathlib.Data.ZMod.Basic

namespace UCFH.BooleanANF

def Cube : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

def Coeffs : Nat → Type
  | 0 => ZMod 2
  | n + 1 => Coeffs n × Coeffs n

def eval : (n : Nat) → Coeffs n → Cube n → ZMod 2
  | 0, c, _ => c
  | n + 1, (a, b), (false, x) => eval n a x
  | n + 1, (a, b), (true, x) => eval n a x + eval n b x

def compile : (n : Nat) → (Cube n → ZMod 2) → Coeffs n
  | 0, f => f ()
  | n + 1, f =>
      (compile n (fun x => f (false, x)),
       compile n (fun x => f (true, x) - f (false, x)))

theorem eval_compile (n : Nat) (f : Cube n → ZMod 2) (x : Cube n) :
    eval n (compile n f) x = f x := by
  induction n with
  | zero =>
    cases x
    rfl
  | succ n ih =>
    rcases x with ⟨bit, tail⟩
    cases bit with
    | false =>
      simp only [eval, compile]
      exact ih (fun y => f (false, y)) tail
    | true =>
      simp only [eval, compile, ih]
      rw [add_comm, sub_add_cancel]

theorem compile_eval (n : Nat) (c : Coeffs n) : compile n (eval n c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases c with ⟨a, b⟩
    have hd : (fun x : Cube n => eval n a x + eval n b x - eval n a x) =
        eval n b := by
      funext x
      rw [add_comm (eval n a x) (eval n b x)]
      simp
    simp only [compile, eval, hd, ih]

theorem eval_injective (n : Nat) : Function.Injective (eval n) := by
  intro a b h
  have he := congrArg (compile n) h
  simpa only [compile_eval] using he

theorem eval_surjective (n : Nat) : Function.Surjective (eval n) := by
  intro f
  refine ⟨compile n f, ?_⟩
  funext x
  exact eval_compile n f x

#print axioms eval_compile
#print axioms compile_eval
#print axioms eval_injective
#print axioms eval_surjective

end UCFH.BooleanANF
