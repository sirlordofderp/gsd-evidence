import MathlibANFMonomials
import Mathlib.Tactic.Ring

namespace UCFH.ANFProduct

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFMonomials
set_option maxHeartbeats 1000000

def unionMask : (n : Nat) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n + 1, (a, i), (b, j) => (a || b, unionMask n i j)

theorem union_weight (n : Nat) (i j : Cube n) :
    weight n (unionMask n i j) ≤ weight n i + weight n j := by
  induction n with
  | zero => simp [weight, unionMask]
  | succ n ih =>
    rcases i with ⟨a, i⟩
    rcases j with ⟨b, j⟩
    have h := ih i j
    cases a <;> cases b <;> simp [unionMask, weight] <;> omega

theorem monomial_mul_apply (n : Nat) (i j x : Cube n) :
    monomial n i x * monomial n j x = monomial n (unionMask n i j) x := by
  induction n with
  | zero => simp [monomial]
  | succ n ih =>
    rcases i with ⟨a, i⟩
    rcases j with ⟨b, j⟩
    rcases x with ⟨c, x⟩
    cases a <;> cases b <;> cases c <;> simp [monomial, unionMask, ih i j x]

theorem monomial_mul (n : Nat) (i j : Cube n) :
    monomial n i * monomial n j = monomial n (unionMask n i j) := by
  funext x
  exact monomial_mul_apply n i j x

def mulBy {n : Nat} (f : Cube n → ZMod 2) :
    (Cube n → ZMod 2) →ₗ[ZMod 2] (Cube n → ZMod 2) where
  toFun g := f * g
  map_add' := fun g h => mul_add f g h
  map_smul' := by
    intro a g
    funext x
    change f x * (a * g x) = a * (f x * g x)
    ring

theorem monomial_mul_mem (n d e : Nat) (i : Cube n) (hi : weight n i ≤ d)
    (g : Cube n → ZMod 2) (hg : g ∈ squarefreeSpan n e) :
    monomial n i * g ∈ squarefreeSpan n (d + e) := by
  have hl : squarefreeSpan n e ≤
      (squarefreeSpan n (d + e)).comap (mulBy (monomial n i)) := by
    change Submodule.span (ZMod 2)
      {f : Cube n → ZMod 2 | ∃ j : Cube n, weight n j ≤ e ∧ f = monomial n j} ≤ _
    refine Submodule.span_le.2 ?_
    intro f hf
    rcases hf with ⟨j, hj, rfl⟩
    change monomial n i * monomial n j ∈ squarefreeSpan n (d + e)
    rw [monomial_mul]
    exact Submodule.subset_span ⟨unionMask n i j,
      (union_weight n i j).trans (Nat.add_le_add hi hj), rfl⟩
  exact hl hg

theorem squarefreeSpan_mul (n d e : Nat) (f g : Cube n → ZMod 2)
    (hf : f ∈ squarefreeSpan n d) (hg : g ∈ squarefreeSpan n e) :
    f * g ∈ squarefreeSpan n (d + e) := by
  have hl : squarefreeSpan n d ≤
      (squarefreeSpan n (d + e)).comap (mulBy g) := by
    change Submodule.span (ZMod 2)
      {h : Cube n → ZMod 2 | ∃ i : Cube n, weight n i ≤ d ∧ h = monomial n i} ≤ _
    refine Submodule.span_le.2 ?_
    intro h hh
    rcases hh with ⟨i, hi, rfl⟩
    change g * monomial n i ∈ squarefreeSpan n (d + e)
    rw [mul_comm]
    exact monomial_mul_mem n d e i hi g hg
  have h : g * f ∈ squarefreeSpan n (d + e) := hl hf
  rw [mul_comm] at h
  exact h

#print axioms union_weight
#print axioms monomial_mul_apply
#print axioms monomial_mul
#print axioms monomial_mul_mem
#print axioms squarefreeSpan_mul

end UCFH.ANFProduct
