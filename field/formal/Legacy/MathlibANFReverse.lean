import MathlibANFMonomials
import Mathlib.Tactic.Ring

namespace UCFH.ANFReverse

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFMonomials
set_option maxHeartbeats 1000000

def extract : (n : Nat) → Cube n → (Cube n → ZMod 2) → ZMod 2
  | 0, _, f => f ()
  | n + 1, (false, m), f => extract n m (fun x => f (false, x))
  | n + 1, (true, m), f => extract n m (fun x => f (true, x) - f (false, x))

theorem extract_eq_coefficient (n : Nat) (m : Cube n) (f : Cube n → ZMod 2) :
    extract n m f = coefficient n (compile n f) m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases m with ⟨b, m⟩
    cases b with
    | false => exact ih m (fun x => f (false, x))
    | true => exact ih m (fun x => f (true, x) - f (false, x))

theorem extract_add (n : Nat) (m : Cube n) (f g : Cube n → ZMod 2) :
    extract n m (f + g) = extract n m f + extract n m g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases m with ⟨b, m⟩
    cases b with
    | false => exact ih m (fun x => f (false, x)) (fun x => g (false, x))
    | true =>
      change extract n m (fun x => f (true, x) + g (true, x) -
        (f (false, x) + g (false, x))) =
          extract n m (fun x => f (true, x) - f (false, x)) +
          extract n m (fun x => g (true, x) - g (false, x))
      rw [← ih m (fun x => f (true, x) - f (false, x))
        (fun x => g (true, x) - g (false, x))]
      apply congrArg (extract n m)
      funext x
      change f (true, x) + g (true, x) - (f (false, x) + g (false, x)) =
        (f (true, x) - f (false, x)) + (g (true, x) - g (false, x))
      ring

theorem extract_smul (n : Nat) (m : Cube n) (a : ZMod 2) (f : Cube n → ZMod 2) :
    extract n m (a • f) = a * extract n m f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases m with ⟨b, m⟩
    cases b with
    | false => exact ih m (fun x => f (false, x))
    | true =>
      change extract n m (fun x => a * f (true, x) - a * f (false, x)) =
        a * extract n m (fun x => f (true, x) - f (false, x))
      rw [← ih m (fun x => f (true, x) - f (false, x))]
      apply congrArg (extract n m)
      funext x
      change a * f (true, x) - a * f (false, x) = a * (f (true, x) - f (false, x))
      ring

def extractLinear (n : Nat) (m : Cube n) : (Cube n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := extract n m
  map_add' := extract_add n m
  map_smul' a f := extract_smul n m a f

theorem extract_zero (n : Nat) (m : Cube n) : extract n m 0 = 0 :=
  map_zero (extractLinear n m)

theorem extract_monomial_self (n : Nat) (m : Cube n) :
    extract n m (monomial n m) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases m with ⟨b, m⟩
    cases b with
    | false => exact ih m
    | true => simpa only [extract, monomial, sub_zero] using ih m

theorem extract_monomial_off (n : Nat) (i j : Cube n) (h : i ≠ j) :
    extract n i (monomial n j) = 0 := by
  induction n with
  | zero =>
    cases i
    cases j
    exact False.elim (h rfl)
  | succ n ih =>
    rcases i with ⟨a, i⟩
    rcases j with ⟨b, j⟩
    cases a with
    | false =>
      cases b with
      | false =>
        exact ih i j (fun e => h (congrArg (fun t => (false, t)) e))
      | true => exact extract_zero n i
    | true =>
      cases b with
      | false =>
        simp only [extract, monomial, sub_self]
        exact extract_zero n i
      | true =>
        have hj : i ≠ j := fun e => h (congrArg (fun t => (true, t)) e)
        simpa only [extract, monomial, sub_zero] using ih i j hj

theorem squarefreeSpan_degree (n d : Nat) (f : Cube n → ZMod 2)
    (hf : f ∈ squarefreeSpan n d) : DegreeBound n d (compile n f) := by
  intro m hm
  have hle : squarefreeSpan n d ≤ LinearMap.ker (extractLinear n m) := by
    change Submodule.span (ZMod 2)
      {g : Cube n → ZMod 2 | ∃ j : Cube n, weight n j ≤ d ∧ g = monomial n j} ≤
      LinearMap.ker (extractLinear n m)
    refine Submodule.span_le.2 ?_
    intro g hg
    rcases hg with ⟨j, hj, rfl⟩
    change extract n m (monomial n j) = 0
    apply extract_monomial_off
    intro he
    subst j
    exact (Nat.not_le_of_lt hm) hj
  rw [← extract_eq_coefficient]
  exact LinearMap.mem_ker.mp (hle hf)

theorem squarefreeSpan_iff_degree (n d : Nat) (c : Coeffs n) :
    eval n c ∈ squarefreeSpan n d ↔ DegreeBound n d c := by
  constructor
  · intro h
    simpa only [compile_eval] using squarefreeSpan_degree n d (eval n c) h
  · exact eval_mem_squarefreeSpan n d c

#print axioms extract_eq_coefficient
#print axioms extract_add
#print axioms extract_smul
#print axioms extract_monomial_self
#print axioms extract_monomial_off
#print axioms squarefreeSpan_degree
#print axioms squarefreeSpan_iff_degree

end UCFH.ANFReverse
