import PathMonitors
import AtlasB36SupportWaiting
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue

/-! REV-015: counterexamples about reachability and duration, not physical
occurrence, cognition, or any empirical identification. -/
namespace GSD40.HittingDelay
open Filter MeasureTheory
open scoped Topology ENNReal BigOperators

theorem nonempty_not_reachable :
    ({true} : Set Bool).Nonempty ∧
    ∀ n : ℕ, ((id : Bool → Bool)^[n]) false ∉ ({true} : Set Bool) := by
  exact ⟨⟨true,rfl⟩, fun n => GSD28.PathMonitors.absorbing_false_never_enters n⟩

open GSD36.SupportWaiting

noncomputable def gateCDF (H : ℕ) : ℝ :=
  expectation (1/2) H (fun w => if follow true w .waiting ≠ .waiting then 1 else 0)

theorem geometric_certain_event_not_deadline :
    Tendsto gateCDF atTop (𝓝 1) ∧ ∀ H, gateCDF H < 1 := by
  refine ⟨eventual_entry (by norm_num) (by norm_num) true, fun H => ?_⟩
  have h : 1-gateCDF H = (1-(1/2:ℝ))^H := failure_through (by norm_num) true H
  have hp := pow_pos (show (0:ℝ) < 1-(1/2:ℝ) by norm_num) H
  linarith

noncomputable def survival (n : ℕ) : ℝ := 1/((n:ℝ)+1)

noncomputable def hitAtom (n : ℕ) : ℝ := survival n - survival (n+1)

theorem survival_decreases (n : ℕ) :
    0 < survival n ∧ survival (n+1) < survival n ∧ survival n ≤ 1 := by
  unfold survival
  push_cast
  constructor
  · positivity
  constructor
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · exact (div_le_iff (by positivity)).2 (by linarith)

theorem hit_atom_positive (n : ℕ) : 0 < hitAtom n :=
  sub_pos.mpr (survival_decreases n).2.1

theorem mass_telescopes (n : ℕ) :
    ∑ i in Finset.range n, hitAtom i = 1-survival n := by
  induction n with
  | zero => norm_num [survival]
  | succ n ih => rw [Finset.sum_range_succ, ih, hitAtom]; ring

theorem total_finite_hit_mass : HasSum hitAtom 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => (hit_atom_positive n).le) 1).2
  simp_rw [mass_telescopes]
  simpa only [sub_zero] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)

noncomputable def hitLaw : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (hitAtom n), by
    apply ENNReal.hasSum_coe.mpr
    rw [← Real.toNNReal_one]
    exact total_finite_hit_mass.toNNReal (fun n => (hit_atom_positive n).le)⟩

/-- The sample n is the chosen countable waiting trajectory, first
absorbed at tick n+1. A live state records the age, not just one bit. -/
def path (sample t : ℕ) : Option ℕ := if t ≤ sample then some t else none

theorem pointwise_finite_hit (n : ℕ) :
    (∀ t < n+1, path n t = some t) ∧ ∀ t ≥ n+1, path n t = none := by
  constructor
  · intro t ht; simp [path, Nat.lt_succ_iff.mp ht]
  · intro t ht
    simp [path, show ¬t ≤ n by omega]

theorem almost_sure_finite_hit :
    hitLaw.toMeasure {n | ∃ t, path n t = none} = 1 := by
  have he : {n | ∃ t, path n t = none} = Set.univ := by
    ext n; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨n+1,(pointwise_finite_hit n).2 _ (le_refl _)⟩
  rw [he]
  exact @measure_univ _ _ hitLaw.toMeasure (PMF.toMeasure.isProbabilityMeasure hitLaw)

theorem exact_survival (H : ℕ) :
    hitLaw.toMeasure {n | path n H ≠ none} = ENNReal.ofReal (survival H) := by
  have he : {n | path n H ≠ none} = (↑(Finset.range H) : Set ℕ)ᶜ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range,
      not_lt]
    by_cases h : H ≤ n <;> simp [path,h]
  letI : IsProbabilityMeasure hitLaw.toMeasure := PMF.toMeasure.isProbabilityMeasure hitLaw
  rw [he, prob_compl_eq_one_sub (Finset.range H).finite_toSet.measurableSet,
    PMF.toMeasure_apply_finset]
  change 1 - (∑ n in Finset.range H, ENNReal.ofReal (hitAtom n)) = _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => (hit_atom_positive n).le), mass_telescopes,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (survival_decreases H).2.2)]
  congr 1
  ring

theorem no_finite_guarantee (H : ℕ) : 0 < hitLaw.toMeasure {n | path n H ≠ none} := by
  rw [exact_survival]
  exact ENNReal.ofReal_pos.mpr (survival_decreases H).1

/-- Live state n can progress to n+1 with this probability, and otherwise
enter the absorbing target. Thus a stationary age-indexed model can use
countably many distinct live states. -/
theorem age_dependent_survival (n : ℕ) :
    survival (n+1) = survival n * (((n:ℝ)+1)/((n:ℝ)+2)) ∧
    0 < ((n:ℝ)+1)/((n:ℝ)+2) ∧ ((n:ℝ)+1)/((n:ℝ)+2) < 1 := by
  constructor
  · unfold survival
    push_cast
    have hp : (n:ℝ)+1 ≠ 0 := by positivity
    have hq : (n:ℝ)+2 ≠ 0 := by positivity
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    field_simp
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem infinite_expected_hitting_time :
    ∫⁻ n : ℕ, ((n+1:ℕ):ℝ≥0∞) ∂hitLaw.toMeasure = ∞ := by
  rw [lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton hitLaw _ (measurableSet_singleton _)]
  have hmoment (n : ℕ) : ((n+1:ℕ):ℝ≥0∞) * hitLaw n = ENNReal.ofReal (survival (n+1)) := by
    change _ * ENNReal.ofReal (hitAtom n) = _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold hitAtom survival
    push_cast
    have hz : (n:ℝ)+1 ≠ 0 := by positivity
    have hz' : (n:ℝ)+1+1 ≠ 0 := by positivity
    field_simp
  simp_rw [hmoment]
  apply ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)) 2).1
  have he (n : ℕ) : ((survival (n+1)).toNNReal:ℝ) = 1 / ((n+2:ℕ):ℝ) := by
    rw [Real.coe_toNNReal _ (survival_decreases (n+1)).1.le]
    norm_num [survival, add_assoc]
  simpa only [he] using h

end GSD40.HittingDelay
