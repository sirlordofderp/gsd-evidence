import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Continuous Ω50, C50/G4/report.md, line 8. Exact support optimum only
for nonnegative diagonal coefficients under rectangular interval calibration,
unit Euclidean queries, and one protected coordinate. No implementation claim.
-/
namespace GSD.B27.DiagonalIntervalSupport

/-- A single predictor must meet tolerance at every possible calibrated value. -/
def Fits (l u t b : ℝ) : Prop := ∀ a : ℝ, l ≤ a → a ≤ u → |b - a| ≤ t

theorem fits_iff_endpoints {l u t b : ℝ} (ordered : l ≤ u) :
    Fits l u t b ↔ u - t ≤ b ∧ b ≤ l + t := by
  constructor
  · intro h
    have hi := (abs_le.mp (h u ordered le_rfl)).1
    have lo := (abs_le.mp (h l le_rfl ordered)).2
    constructor <;> linarith
  · intro h a hla hau
    apply abs_le.mpr
    constructor <;> linarith [h.1, h.2]

/-- Inputs are the nonnegative l,u, not already chosen representatives. -/
noncomputable def choose (exact : Bool) (l u t : ℝ) : ℝ :=
  if exact then l else if u ≤ t then 0 else (l + u) / 2

def Accept (exact : Bool) (l u t b : ℝ) : Prop :=
  0 ≤ b ∧ Fits l u t b ∧ (exact = true → ∀ a : ℝ, l ≤ a → a ≤ u → b = a)

theorem coordinate_feasible {l u t : ℝ} {e : Bool}
    (hl : 0 ≤ l) (hu : l ≤ u) (ht : 0 ≤ t) :
    (∃ b, Accept e l u t b) ↔ u - l ≤ 2 * t ∧ (e = true → l = u) := by
  constructor
  · rintro ⟨b, _, h, he⟩
    have h' := (fits_iff_endpoints hu).mp h
    refine ⟨by linarith [h'.1, h'.2], ?_⟩
    intro et
    exact (he et l le_rfl hu).symm.trans (he et u hu le_rfl)
  · rintro ⟨width, fixed⟩
    cases e with
    | false =>
      refine ⟨(l + u) / 2, by linarith, (fits_iff_endpoints hu).mpr ?_, by simp⟩
      constructor <;> linarith
    | true =>
      have eq := fixed rfl
      subst u
      refine ⟨l, hl, (fits_iff_endpoints le_rfl).mpr ?_, ?_⟩
      · constructor <;> linarith
      · intro _ a ha hb
        exact le_antisymm ha hb

theorem chosen_accepts {l u t : ℝ} {e : Bool}
    (hl : 0 ≤ l) (hu : l ≤ u) (ht : 0 ≤ t)
    (width : u - l ≤ 2 * t) (fixed : e = true → l = u) :
    Accept e l u t (choose e l u t) := by
  cases e with
  | true =>
    have eq := fixed rfl
    subst u
    change Accept true l l t l
    refine ⟨hl, (fits_iff_endpoints le_rfl).mpr ?_, ?_⟩
    · constructor <;> linarith
    · intro _ a ha hb
      exact le_antisymm ha hb
  | false =>
    unfold choose
    simp only [Bool.false_eq_true, if_false]
    split
    · next small =>
      refine ⟨le_rfl, (fits_iff_endpoints hu).mpr ?_, by simp⟩
      constructor <;> linarith
    · refine ⟨by linarith, (fits_iff_endpoints hu).mpr ?_, by simp⟩
      constructor <;> linarith

theorem zero_competitor_forces_zero {l u t b : ℝ} {e : Bool}
    (hu : l ≤ u) (h : Accept e l u t b) (hz : b = 0) :
    choose e l u t = 0 := by
  subst b
  cases e with
  | true => exact (h.2.2 rfl l le_rfl hu).symm
  | false =>
    have lb := ((fits_iff_endpoints hu).mp h.2.1).1
    have small : u ≤ t := by linarith
    simp [choose, small]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped BigOperators

/-- Uniform unit-ball error of the two diagonal quadratic forms, for every
admissible source, not just the midpoint or a finite sample. -/
theorem unit_ball_iff_coordinate (l u b : ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (ordered : ∀ i, l i ≤ u i) :
    (∀ i, Fits (l i) (u i) t (b i)) ↔
    ∀ a : ι → ℝ, (∀ i, l i ≤ a i ∧ a i ≤ u i) →
      ∀ x : ι → ℝ, (∑ i, (x i)^2) ≤ 1 →
        |∑ i, (b i - a i) * (x i)^2| ≤ t := by
  constructor
  · intro h a ha x hx
    calc
      _ ≤ ∑ i, |(b i - a i) * (x i)^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, t * (x i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (sq_nonneg (x i))]
        exact mul_le_mul_of_nonneg_right (h i (a i) (ha i).1 (ha i).2) (sq_nonneg _)
      _ = t * ∑ i, (x i)^2 := (Finset.mul_sum ..).symm
      _ ≤ t := by simpa using mul_le_mul_of_nonneg_left hx ht
  · intro h i v hv hw
    let a : ι → ℝ := fun j => if j = i then v else l j
    let x : ι → ℝ := fun j => if j = i then 1 else 0
    have ha : ∀ j, l j ≤ a j ∧ a j ≤ u j := by
      intro j
      by_cases e : j = i
      · subst j; simpa [a] using And.intro hv hw
      · simp [a, e, ordered j]
    have hx : (∑ j, (x j)^2) ≤ 1 := by
      simp [x, ite_pow]
    have out := h a ha x hx
    simpa [x, a, ite_pow, mul_ite] using out

/-- Explicit support of a finite diagonal candidate. -/
noncomputable def support (b : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => b i ≠ 0

/-- Feasibility and minimum number of stored nonzero coefficients, including
the protected axis when its specified value is nonzero. -/
theorem minimum_support (l u : ι → ℝ) (p : ι) (t : ℝ)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, l i ≤ u i) (ht : 0 ≤ t)
    (width : ∀ i, u i - l i ≤ 2 * t) (fixed : l p = u p) :
    let c := fun i => choose (decide (i = p)) (l i) (u i) t
    (∀ i, Accept (decide (i = p)) (l i) (u i) t (c i)) ∧
      ∀ b : ι → ℝ, (∀ i, Accept (decide (i = p)) (l i) (u i) t (b i)) →
        support c ⊆ support b ∧ (support c).card ≤ (support b).card := by
  dsimp only
  constructor
  · intro i
    apply chosen_accepts (hl i) (hu i) ht (width i)
    intro h
    have eq : i = p := of_decide_eq_true h
    simpa [eq] using fixed
  · intro b hb
    have inc : support (fun i => choose (decide (i = p)) (l i) (u i) t) ⊆ support b := by
      intro i hi
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro z
      exact hi (zero_competitor_forces_zero (hu i) (hb i) z)
    exact ⟨inc, Finset.card_le_card inc⟩

end GSD.B27.DiagonalIntervalSupport
