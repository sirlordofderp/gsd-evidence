import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! REV-010: uncalibrated finite-coordinate affine scores. The objective
below is a Euclidean squared norm, not a calibrated physical quantity. -/
namespace GSD40.ScoreScale
noncomputable section
open scoped BigOperators Topology
open Filter

variable {I X : Type} [Fintype I]

def encScale (c : ℝ) (z : I → ℝ) : I → ℝ := fun i => c * z i

def readScale (c : ℝ) (r : I → ℝ) : I → ℝ := fun i => c⁻¹ * r i

def score (z r : I → ℝ) (β : ℝ) : ℝ := (∑ i, z i * r i) + β

def squareNorm (z : I → ℝ) : ℝ := ∑ i, (z i)^2

def totalSquareNorm [Fintype X] (z : X → I → ℝ) : ℝ := ∑ x, squareNorm (z x)

/-- Rescale each encoder coordinate and the paired reader by reciprocal
nonzero factors. Even scores with an offset are unchanged. -/
theorem score_invariant (c : ℝ) (hc : c ≠ 0) (z r : I → ℝ) (β : ℝ) :
    score (encScale c z) (readScale c r) β = score z r β := by
  simp only [score, encScale, readScale]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  field_simp
  ring

theorem square_norm_scales (c : ℝ) (z : I → ℝ) :
    squareNorm (encScale c z) = c^2 * squareNorm z := by
  simp only [squareNorm, encScale, mul_pow, Finset.mul_sum]

theorem total_norm_scales [Fintype X] (c : ℝ) (z : X → I → ℝ) :
    totalSquareNorm (fun x => encScale c (z x)) = c^2 * totalSquareNorm z := by
  simp only [totalSquareNorm, square_norm_scales, Finset.mul_sum]

/-- The limit uses strictly positive scales approaching zero. It does not
use a reader at scale zero. -/
theorem square_norm_positive_limit (z : I → ℝ) :
    Tendsto (fun c : ℝ => squareNorm (encScale c z)) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 0) := by
  simp only [square_norm_scales]
  have h : Tendsto (fun c : ℝ => c^2 * squareNorm z) (𝓝 (0:ℝ))
      (𝓝 ((0:ℝ)^2 * squareNorm z)) := (tendsto_id.pow 2).mul tendsto_const_nhds
  simpa using h.mono_left nhdsWithin_le_nhds

theorem total_norm_positive_limit [Fintype X] (z : X → I → ℝ) :
    Tendsto (fun c : ℝ => totalSquareNorm (fun x => encScale c (z x)))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 0) := by
  simp only [total_norm_scales]
  have h : Tendsto (fun c : ℝ => c^2 * totalSquareNorm z) (𝓝 (0:ℝ))
      (𝓝 ((0:ℝ)^2 * totalSquareNorm z)) := (tendsto_id.pow 2).mul tendsto_const_nhds
  simpa using h.mono_left nhdsWithin_le_nhds

theorem rescale_preserves_labels (c : ℝ) (hc : c ≠ 0) (z : X → I → ℝ) :
    Function.Injective (fun x => encScale c (z x)) ↔ Function.Injective z := by
  constructor
  · intro h x y e
    exact h (congrArg (encScale c) e)
  · intro h x y e
    apply h
    funext i
    exact mul_left_cancel₀ hc (congrFun e i)

/-- A positive finite sum of squared code norms can be strictly reduced,
preserving every supplied affine score for every encoded input. -/
theorem strict_shrink [Fintype X] {Q : Type}
    (z : X → I → ℝ) (r : Q → I → ℝ) (β : Q → ℝ) (hp : 0 < totalSquareNorm z) :
    (∀ x q, score (encScale (1/2) (z x)) (readScale (1/2) (r q)) (β q) =
      score (z x) (r q) (β q)) ∧
      totalSquareNorm (fun x => encScale (1/2) (z x)) < totalSquareNorm z := by
  refine ⟨fun x q => score_invariant _ (by norm_num) _ _ _, ?_⟩
  rw [total_norm_scales]
  simpa only [one_mul] using mul_lt_mul_of_pos_right
    (by norm_num : ((1/2:ℝ)^2) < 1) hp

def signValue (x : Bool) : ℝ := if x then 1 else -1

def signCode (x : Bool) (_ : Unit) : ℝ := signValue x

def unitReader (_ : Unit) : ℝ := 1

/-- Both distinct labels and their opposite scores persist at every positive
scale, so the vanishing norm is not caused by making the task constant. -/
theorem fixed_two_label_witness (c : ℝ) (hc : 0 < c) :
    Function.Injective (fun x => encScale c (signCode x)) ∧
      (∀ x, score (encScale c (signCode x)) (readScale c unitReader) 0 = signValue x) ∧
      (∀ x, squareNorm (encScale c (signCode x)) = c^2) ∧
      Fintype.card Bool = 2 := by
  refine ⟨(rescale_preserves_labels c hc.ne' signCode).mpr ?_, ?_, ?_, Fintype.card_bool⟩
  · intro x y e
    have hh := congrFun e ()
    cases x <;> cases y <;> simp [signCode, signValue] at hh ⊢
  · intro x
    rw [score_invariant _ hc.ne']
    simp [score, unitReader, signCode]
  · intro x
    rw [square_norm_scales]
    cases x <;> norm_num [squareNorm, signCode, signValue]

end
end GSD40.ScoreScale
