import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Prod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! BRG-054: finite jump-generator calculation and independent path-law projection.
The edge-log expression is not here identified with a path-space KL limit or heat. -/
namespace GSD31.HiddenCycle
noncomputable section
open MeasureTheory

inductive Site | u | v | w

/-- Rates on the three distinct directed edges in each orientation; no self jump. -/
def jump (a b : ℝ) : Site → Site → ℝ
  | .u, .v | .v, .w | .w, .u => a
  | .v, .u | .w, .v | .u, .w => b
  | _, _ => 0

def sum3 (f : Site → ℝ) : ℝ := f .u + f .v + f .w
def π (_ : Site) : ℝ := 1/3
def generator (a b : ℝ) (f : Site → ℝ) (i : Site) : ℝ :=
  sum3 (fun j => jump a b i j * (f j - f i))

/-- The uniform law has mass one and annihilates the generator on every test. -/
theorem stationary (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ i j, 0 ≤ jump a b i j) ∧ sum3 π = 1 ∧
    (∀ f, sum3 (fun i => π i * generator a b f i) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> simp [jump, ha.le, hb.le]
  · norm_num [sum3, π]
  · intro f; simp only [sum3, π, generator, jump]; ring

/-- Sum of stationary forward flux times log of forward/reversed flux ratio.
The diagonal is omitted; `jump` does not represent a waiting-time density. -/
def edgeTerm (a b : ℝ) (i j : Site) : ℝ :=
  let f := π i * jump a b i j
  let r := π j * jump a b j i
  f * Real.log (f/r)

def edgeLogSum (a b : ℝ) : ℝ :=
  edgeTerm a b .u .v + edgeTerm a b .v .u +
  edgeTerm a b .v .w + edgeTerm a b .w .v +
  edgeTerm a b .w .u + edgeTerm a b .u .w

theorem imbalance (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    edgeLogSum a b = (a-b) * Real.log (a/b) := by
  have ab : ((1/3 : ℝ)*a)/((1/3)*b) = a/b := by
    rw [mul_div_mul_left _ _ (by norm_num : (1/3:ℝ) ≠ 0)]
  have ba : ((1/3 : ℝ)*b)/((1/3)*a) = b/a := by
    rw [mul_div_mul_left _ _ (by norm_num : (1/3:ℝ) ≠ 0)]
  simp only [edgeLogSum, edgeTerm, jump, π, ab, ba,
    Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
  ring

theorem zero_vs_positive : edgeLogSum 1 1 = 0 ∧ 0 < edgeLogSum 2 1 := by
  rw [imbalance 1 1 (by norm_num) (by norm_num), imbalance 2 1 (by norm_num) (by norm_num)]
  norm_num [Real.log_pos (by norm_num : (1:ℝ) < 2)]

/-- Take X and H to be entire observed and hidden histories, not one-time states.
This is conditional on product laws; it does not construct a jump-path measure. -/
theorem same_visible_history {X H : Type*} [MeasurableSpace X] [MeasurableSpace H]
    (μ : Measure X) (ν κ : Measure H) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] :
    (μ.prod ν).fst = μ ∧ (μ.prod κ).fst = μ :=
  ⟨Measure.fst_prod, Measure.fst_prod⟩

end
end GSD31.HiddenCycle
