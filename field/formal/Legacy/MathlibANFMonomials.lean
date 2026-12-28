import MathlibANFDegree
import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.ANFMonomials

open UCFH.BooleanANF UCFH.ANFDegree
set_option maxHeartbeats 1000000

def masks : (n : Nat) → List (Cube n)
  | 0 => [()]
  | n + 1 => (masks n).map (fun m => (false, m)) ++
      (masks n).map (fun m => (true, m))

def monomial : (n : Nat) → Cube n → Cube n → ZMod 2
  | 0, _, _ => 1
  | n + 1, (false, m), (_, x) => monomial n m x
  | n + 1, (true, _), (false, _) => 0
  | n + 1, (true, m), (true, x) => monomial n m x

theorem sum_zeros {X : Type*} (xs : List X) :
    (xs.map (fun _ => (0 : ZMod 2))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, add_zero]

theorem eval_sum (n : Nat) (c : Coeffs n) (x : Cube n) :
    eval n c x =
      ((masks n).map (fun m => coefficient n c m * monomial n m x)).sum := by
  induction n with
  | zero =>
    cases x
    simp [masks, eval, coefficient, monomial]
  | succ n ih =>
    rcases c with ⟨a, b⟩
    rcases x with ⟨bit, tail⟩
    cases bit with
    | false =>
      simp only [masks, eval, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, coefficient, monomial, mul_zero, sum_zeros, add_zero]
      exact ih a tail
    | true =>
      simp only [masks, eval, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, coefficient, monomial]
      rw [← ih a tail, ← ih b tail]

def squarefreeSpan (n d : Nat) : Submodule (ZMod 2) (Cube n → ZMod 2) :=
  Submodule.span (ZMod 2)
    {g | ∃ m : Cube n, weight n m ≤ d ∧ g = monomial n m}

theorem weighted_monomial_mem (n d : Nat) (c : Coeffs n)
    (h : DegreeBound n d c) (m : Cube n) :
    (fun x => coefficient n c m * monomial n m x) ∈ squarefreeSpan n d := by
  by_cases hd : weight n m ≤ d
  · have hm : monomial n m ∈ squarefreeSpan n d := by
      change monomial n m ∈ Submodule.span (ZMod 2)
        {g : Cube n → ZMod 2 | ∃ j : Cube n, weight n j ≤ d ∧ g = monomial n j}
      exact Submodule.subset_span ⟨m, hd, rfl⟩
    exact (squarefreeSpan n d).smul_mem (coefficient n c m) hm
  · have hz := h m (Nat.lt_of_not_ge hd)
    have he : (fun x => coefficient n c m * monomial n m x) =
        (0 : Cube n → ZMod 2) := by
      funext x
      change coefficient n c m * monomial n m x = 0
      rw [hz, zero_mul]
    rw [he]
    exact (squarefreeSpan n d).zero_mem

theorem weighted_sum_mem (n d : Nat) (c : Coeffs n)
    (h : DegreeBound n d c) (ms : List (Cube n)) :
    (fun x => (ms.map (fun m => coefficient n c m * monomial n m x)).sum) ∈
      squarefreeSpan n d := by
  induction ms with
  | nil => exact (squarefreeSpan n d).zero_mem
  | cons m ms ih =>
    have he :
        (fun x => ((m :: ms).map
          (fun j => coefficient n c j * monomial n j x)).sum) =
        (fun x => coefficient n c m * monomial n m x) +
          (fun x => (ms.map (fun j => coefficient n c j * monomial n j x)).sum) := by
      funext x
      change ((m :: ms).map (fun j => coefficient n c j * monomial n j x)).sum =
        coefficient n c m * monomial n m x +
          (ms.map (fun j => coefficient n c j * monomial n j x)).sum
      simp only [List.map_cons, List.sum_cons]
    rw [he]
    exact (squarefreeSpan n d).add_mem (weighted_monomial_mem n d c h m) ih

theorem eval_mem_squarefreeSpan (n d : Nat) (c : Coeffs n)
    (h : DegreeBound n d c) : eval n c ∈ squarefreeSpan n d := by
  have he : eval n c = fun x =>
      ((masks n).map (fun m => coefficient n c m * monomial n m x)).sum := by
    funext x
    exact eval_sum n c x
  rw [he]
  exact weighted_sum_mem n d c h (masks n)

#print axioms eval_sum
#print axioms weighted_monomial_mem
#print axioms weighted_sum_mem
#print axioms eval_mem_squarefreeSpan

end UCFH.ANFMonomials
