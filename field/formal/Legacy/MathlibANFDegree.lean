import MathlibANF

namespace UCFH.ANFDegree

open UCFH.BooleanANF

-- A Boolean mask picks the coefficient of its squarefree monomial.
def coefficient : (n : Nat) → Coeffs n → Cube n → ZMod 2
  | 0, c, _ => c
  | n + 1, (a, _), (false, mask) => coefficient n a mask
  | n + 1, (_, b), (true, mask) => coefficient n b mask

def weight : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n + 1, (false, mask) => weight n mask
  | n + 1, (true, mask) => weight n mask + 1

def DegreeBound (n d : Nat) (c : Coeffs n) : Prop :=
  ∀ mask : Cube n, d < weight n mask → coefficient n c mask = 0

def headDifference (n : Nat) (f : Cube (n + 1) → ZMod 2) (x : Cube n) :
    ZMod 2 :=
  f (true, x) - f (false, x)

theorem headDifference_eval (n : Nat) (a b : Coeffs n) (x : Cube n) :
    headDifference n (eval (n + 1) (a, b)) x = eval n b x := by
  change eval n a x + eval n b x - eval n a x = eval n b x
  rw [add_comm (eval n a x) (eval n b x)]
  simp

theorem compile_headDifference (n : Nat) (a b : Coeffs n) :
    compile n (headDifference n (eval (n + 1) (a, b))) = b := by
  have he : headDifference n (eval (n + 1) (a, b)) = eval n b := by
    funext x
    exact headDifference_eval n a b x
  rw [he, compile_eval]

theorem degree_successor_iff (n d : Nat) (a b : Coeffs n) :
    DegreeBound (n + 1) (d + 1) (a, b) ↔
      DegreeBound n (d + 1) a ∧ DegreeBound n d b := by
  constructor
  · intro h
    constructor
    · intro mask hmask
      exact h (false, mask) hmask
    · intro mask hmask
      have hs : d + 1 < weight (n + 1) (true, mask) := by
        change d + 1 < weight n mask + 1
        exact Nat.succ_lt_succ hmask
      exact h (true, mask) hs
  · intro h mask hmask
    rcases mask with ⟨bit, tail⟩
    cases bit with
    | false => exact h.1 tail hmask
    | true =>
      change d + 1 < weight n tail + 1 at hmask
      exact h.2 tail (Nat.lt_of_succ_lt_succ hmask)

theorem headDifference_lowers (n d : Nat) (a b : Coeffs n)
    (h : DegreeBound (n + 1) (d + 1) (a, b)) :
    DegreeBound n d (compile n (headDifference n (eval (n + 1) (a, b)))) := by
  rw [compile_headDifference]
  exact ((degree_successor_iff n d a b).mp h).2

theorem head_independent_iff (n : Nat) (a b : Coeffs n) :
    (∀ x : Cube n, eval (n + 1) (a, b) (false, x) =
      eval (n + 1) (a, b) (true, x)) ↔ (∀ x : Cube n, eval n b x = 0) := by
  constructor
  · intro h x
    rw [← headDifference_eval n a b x]
    change eval (n + 1) (a, b) (true, x) -
      eval (n + 1) (a, b) (false, x) = 0
    exact sub_eq_zero.mpr (h x).symm
  · intro h x
    change eval n a x = eval n a x + eval n b x
    rw [h x, add_zero]

#print axioms headDifference_eval
#print axioms compile_headDifference
#print axioms degree_successor_iff
#print axioms headDifference_lowers
#print axioms head_independent_iff

end UCFH.ANFDegree
