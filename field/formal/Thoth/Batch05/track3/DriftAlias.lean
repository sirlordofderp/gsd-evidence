import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace GSD5.Gen124

abbrev Word (n : Nat) := Fin n → Bool

/-- Unnormalized as algebra for arbitrary reals; probabilities for 0 ≤ p ≤ 1. -/
def flips (p : ℝ) (u : Word n) : ℝ :=
  ∏ i : Fin n, if u i then p else 1 - p

def obs (a b : ℝ) (y : Word n) : ℝ :=
  ∑ u : Word n, ∑ v : Word n,
    if (fun i => xor (u i) (v i)) = y then flips a u * flips b v else 0

theorem alias_all_words (a b : ℝ) (y : Word n) : obs a b y = obs b a y := by
  unfold obs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  simp only [Bool.xor_comm (v _) (u _), mul_comm (flips a v) (flips b u)]

/-- Even an estimator given all exact observed increment-word masses at all lengths
cannot universally recover the first hidden component's one-step flip probability. -/
theorem no_universal_estimator (a b : ℝ) (ne : a ≠ b) :
    ¬ ∃ est : ((n : Nat) → Word n → ℝ) → ℝ,
       est (fun _ y => obs a b y) = a ∧ est (fun _ y => obs b a y) = b := by
  rintro ⟨est,h₁,h₂⟩
  have he : (fun (n : Nat) (y : Word n) => obs a b y) =
      (fun (n : Nat) (y : Word n) => obs b a y) := by
    funext n y; exact alias_all_words a b y
  exact ne (h₁.symm.trans ((congrArg est he).trans h₂))

/-- Marginal endpoint error relative to known initial hidden bit, before conditioning
on a particular observation transcript. -/
def risk (a : ℝ) : Nat → ℝ
  | 0 => 0
  | h+1 => risk a h * (1-a) + (1-risk a h)*a

theorem risk_exact (a : ℝ) (h : Nat) : risk a h = (1-(1-2*a)^h)/2 := by
  induction h with
  | zero => simp [risk]
  | succ h ih => rw [risk, ih, pow_succ]; ring

end GSD5.Gen124
#print axioms GSD5.Gen124.alias_all_words
#print axioms GSD5.Gen124.no_universal_estimator
#print axioms GSD5.Gen124.risk_exact
