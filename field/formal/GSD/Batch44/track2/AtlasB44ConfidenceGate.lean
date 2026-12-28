import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic

/-! GS-T4 scoped statistical gate: the only probability assumptions are
explicit one-sided bounds on a fixed finite family of checks. No sampling
bound or candidate-validation procedure is proved. -/
namespace GSD44.ConfidenceGate
open MeasureTheory
open scoped ENNReal BigOperators

structure Check where
  horizon : ℝ
  cost : ℝ
  validation : ℝ
  mean : ℝ
  service : ℝ
  validationSlack : ℝ
  serviceSlack : ℝ
  horizon_nonneg : 0 ≤ horizon

def clears (q : Check) : Prop :=
  q.cost < q.horizon * (q.validation - q.validationSlack - q.serviceSlack)

def misses (q : Check) : Prop := q.horizon * q.service ≤ q.cost

def badValidation (q : Check) : Prop := q.mean + q.validationSlack < q.validation

def badService (q : Check) : Prop := q.service < q.mean - q.serviceSlack

theorem good_events_imply_strict_saving (q : Check)
    (hv : ¬ badValidation q) (hs : ¬ badService q) (ha : clears q) :
    q.cost < q.horizon * q.service := by
  have hval : q.validation ≤ q.mean + q.validationSlack := le_of_not_gt hv
  have hsvc : q.mean - q.serviceSlack ≤ q.service := le_of_not_gt hs
  have hb : q.validation - q.validationSlack - q.serviceSlack ≤ q.service := by linarith
  exact ha.trans_le (mul_le_mul_of_nonneg_left hb q.horizon_nonneg)

theorem accepted_failure_requires_deviation (q : Check) (ha : clears q) (hf : misses q) :
    badValidation q ∨ badService q := by
  by_contra! h
  exact (not_lt_of_ge hf) (good_events_imply_strict_saving q h.1 h.2 ha)

variable {Ω I : Type*} [MeasurableSpace Ω]

def badV (q : I → Ω → Check) (eligible : I → Ω → Prop) (i : I) : Set Ω :=
  {ω | eligible i ω ∧ badValidation (q i ω)}

def badS (q : I → Ω → Check) (eligible : I → Ω → Prop) (i : I) : Set Ω :=
  {ω | eligible i ω ∧ badService (q i ω)}

def failure (q : I → Ω → Check) (eligible : I → Ω → Prop) : Set Ω :=
  {ω | ∃ i, eligible i ω ∧ clears (q i ω) ∧ misses (q i ω)}

theorem failures_subset_union (q : I → Ω → Check) (eligible : I → Ω → Prop) :
    failure q eligible ⊆ ⋃ i, badV q eligible i ∪ badS q eligible i := by
  rintro ω ⟨i,he,ha,hf⟩
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  rcases accepted_failure_requires_deviation (q i ω) ha hf with hv | hs
  · exact Or.inl ⟨he,hv⟩
  · exact Or.inr ⟨he,hs⟩

/-- Simultaneous certificate for a fixed finite family of checks. Only the
supplied event bounds, not independence of the phase events, enter here. -/
theorem finite_event_risk_bound [Fintype I] (μ : Measure Ω)
    (q : I → Ω → Check) (eligible : I → Ω → Prop) (v s : I → ℝ≥0∞)
    (hv : ∀ i, μ (badV q eligible i) ≤ v i)
    (hs : ∀ i, μ (badS q eligible i) ≤ s i) :
    μ (failure q eligible) ≤ ∑ i, (v i + s i) := by
  calc
    _ ≤ μ (⋃ i, badV q eligible i ∪ badS q eligible i) :=
      measure_mono (failures_subset_union q eligible)
    _ ≤ ∑ i, μ (badV q eligible i ∪ badS q eligible i) := measure_iUnion_fintype_le μ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ =>
      (measure_union_le _ _).trans (add_le_add (hv i) (hs i)))

/-- At most p proposal positions, with supplied one-sided budgets δ/(2p).
The measure can represent an explicitly fixed conditioning context. -/
theorem equal_budgets_control_failure [Fintype I] (μ : Measure Ω)
    (q : I → Ω → Check) (eligible : I → Ω → Prop) (p : ℕ) (δ : ℝ≥0∞)
    (hp : 0 < p) (hcap : Fintype.card I ≤ p)
    (hv : ∀ i, μ (badV q eligible i) ≤ δ/(2*(p:ℝ≥0∞)))
    (hs : ∀ i, μ (badS q eligible i) ≤ δ/(2*(p:ℝ≥0∞))) :
    μ (failure q eligible) ≤ δ := by
  refine (finite_event_risk_bound μ q eligible _ _ hv hs).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp' : (p:ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hf : (2:ℝ≥0∞)*(p:ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top 2) (ENNReal.natCast_ne_top p)
  have hz : (2:ℝ≥0∞)*(p:ℝ≥0∞) ≠ 0 := mul_ne_zero (by norm_num) hp'
  let b := δ/(2*(p:ℝ≥0∞))
  change (Fintype.card I : ℝ≥0∞)*(b+b) ≤ δ
  calc
    _ ≤ (p:ℝ≥0∞)*(b+b) := mul_le_mul_right' (by exact_mod_cast hcap) _
    _ = (2*(p:ℝ≥0∞))*b := by rw [← two_mul, ← mul_assoc, mul_comm (p:ℝ≥0∞) 2]
    _ = _ := ENNReal.mul_div_cancel' hz hf

end GSD44.ConfidenceGate
