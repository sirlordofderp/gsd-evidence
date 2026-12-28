import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset

namespace GSD26.HiddenKernel
open scoped BigOperators

variable {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
variable (D : V →+ V) (B : V →+ H) (R : H →+ V) (C : H →+ H)

/-- Applying a single block repeatedly, with the identity at lag zero. -/
def applyN {X : Type*} (F : X → X) : ℕ → X → X
  | 0, x => x
  | t+1, x => F (applyN F t x)

def evolve : ℕ → V × H → V × H
  | 0, x => x
  | n+1, x =>
    let p := evolve n x
    (D p.1 + R p.2, B p.1 + C p.2)

/-- The exact initial hidden state and all earlier visible inputs contribute.
Index j is lag, so the most recent visible state occurs at j=0. -/
theorem hidden_unroll (y : ℕ → V) (h : ℕ → H)
    (hh : ∀ t, h (t+1) = B (y t) + C (h t)) (t : ℕ) :
    h t = applyN C t (h 0) +
      ∑ j ∈ Finset.range t, applyN C j (B (y (t-1-j))) := by
  induction t with
  | zero => simp [applyN]
  | succ t ih =>
    rw [hh t, ih, map_add, map_sum, Finset.sum_range_succ']
    simp only [applyN,Nat.add_sub_cancel,Nat.sub_zero]
    have hs : ∀ j, t-(j+1) = t-1-j := by intro j; omega
    have he : (∑ j ∈ Finset.range t, C (applyN C j (B (y (t - (j+1)))))) =
        ∑ j ∈ Finset.range t, C (applyN C j (B (y (t-1-j)))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hs j]
    rw [he]
    ac_rfl

theorem visible_elimination (y : ℕ → V) (h : ℕ → H)
    (hy : ∀ t, y (t+1) = D (y t) + R (h t))
    (hh : ∀ t, h (t+1) = B (y t) + C (h t)) (t : ℕ) :
    y (t+1) = D (y t) + R (applyN C t (h 0)) +
      ∑ j ∈ Finset.range t, R (applyN C j (B (y (t-1-j)))) := by
  rw [hy,hidden_unroll B C y h hh t,map_add,map_sum,add_assoc]

theorem two_step_discrepancy (x : V) :
    (evolve D B R C 2 (x,0)).1 - D (D x) = R (B x) := by
  simp [evolve]

theorem uncoupled_evolution (hB : ∀ x, B x = 0) (x : V) (n : ℕ) :
    evolve D B R C n (x,0) = (applyN D n x,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evolve,ih,applyN,hB]

/-- In an orthogonal splitting of a real self-adjoint operator the two cross
blocks are adjoints. No contraction, limit, inverse, or zero-history
assumption is used beyond starting the full dynamics at (x,0). -/
theorem compression_exact_iff [InnerProductSpace ℝ V] [InnerProductSpace ℝ H]
    (hadj : ∀ x h, @inner ℝ V _ x (R h) = @inner ℝ H _ (B x) h) :
    (∀ n x, (evolve D B R C n (x,0)).1 = applyN D n x) ↔ ∀ x, B x = 0 := by
  constructor
  · intro hex x
    have ht := two_step_discrepancy D B R C x
    rw [hex] at ht
    change D (D x) - D (D x) = R (B x) at ht
    have hz : R (B x) = 0 := by simpa using ht.symm
    have h := (hadj x (B x)).symm
    rw [hz, inner_zero_right] at h
    exact (inner_self_eq_zero.mp h)
  · intro hb n x
    exact congrArg Prod.fst (uncoupled_evolution D B R C hb x n)

end GSD26.HiddenKernel
