import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! BRG-045: binary carries of an exact real rotation with unweighted
worst-case error over every initial phase in [0,1). The lower bound uses
finite orbit averages, without an equidistribution assumption. -/
namespace GSD37.CarryMinimax
open Filter
open scoped BigOperators Topology

noncomputable def carry (a x : ℝ) (j : ℕ) : ℤ :=
  ⌊x + ((j+1 : ℕ) : ℝ)*a⌋ - ⌊x + (j:ℝ)*a⌋

noncomputable def beta (a : ℝ) : ℝ := min a (1-a)

noncomputable def err (a x : ℝ) (j : ℕ) (b : Bool) : ℤ :=
  if b then 1 - carry a x j else carry a x j

noncomputable def loss (a : ℝ) (N : ℕ) (w : ℕ → Bool) (x : ℝ) : ℤ :=
  ∑ j in Finset.range N, err a x j (w j)

noncomputable def R (a : ℝ) (N : ℕ) : ℕ := ⌈(N:ℝ) * beta a⌉₊

theorem carry_binary {a : ℝ} (ha : 0 < a) (ha' : a < 1) (x : ℝ) (j : ℕ) :
    carry a x j = 0 ∨ carry a x j = 1 := by
  let y := x + (j:ℝ)*a
  have h : x + ((j+1 : ℕ):ℝ)*a = y+a := by push_cast; dsimp [y]; ring
  have hlo : ⌊y⌋ ≤ ⌊y+a⌋ := Int.floor_mono (by linarith)
  have hup : ⌊y+a⌋ < ⌊y⌋+2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one y]
  change ⌊x + ((j+1:ℕ):ℝ)*a⌋ - ⌊y⌋ = 0 ∨ ⌊x + ((j+1:ℕ):ℝ)*a⌋ - ⌊y⌋ = 1
  rw [h]; omega

theorem carry_telescope (a x : ℝ) (N : ℕ) :
    ∑ j in Finset.range N, carry a x j = ⌊x+(N:ℝ)*a⌋ - ⌊x⌋ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold carry
    ring

theorem majority_bound (a : ℝ) (N : ℕ) :
    ∃ b : Bool, ∀ x ∈ Set.Ico (0:ℝ) 1, loss a N (fun _ => b) x ≤ (R a N : ℤ) := by
  by_cases h : a ≤ 1-a
  · refine ⟨false, fun x hx => ?_⟩
    have h₀ : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr hx
    simp only [loss, err, Bool.false_eq_true, if_false, carry_telescope, h₀, sub_zero]
    have h₁ : (N:ℝ)*a ≤ (R a N:ℝ) := by
      simpa only [R, beta, min_eq_left h] using (Nat.le_ceil ((N:ℝ)*a))
    apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    exact add_lt_add_of_lt_of_le hx.2 h₁ |>.trans_eq (by ring)
  · refine ⟨true, fun x hx => ?_⟩
    have h₀ : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr hx
    have h' : 1-a ≤ a := le_of_lt (lt_of_not_ge h)
    have h₁ : (N:ℝ)*(1-a) ≤ (R a N:ℝ) := by
      simpa only [R, beta, min_eq_right h'] using (Nat.le_ceil ((N:ℝ)*(1-a)))
    simp only [loss, err, if_true, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, carry_telescope, h₀, sub_zero]
    apply Int.lt_add_one_iff.mp
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [hx.1, Int.lt_floor_add_one (x+(N:ℝ)*a)]

theorem orbit_carry (a : ℝ) (i j : ℕ) :
    carry a (Int.fract ((i:ℝ)*a)) j =
    ⌊((i:ℝ)+(j:ℝ)+1)*a⌋ - ⌊((i:ℝ)+(j:ℝ))*a⌋ := by
  have hs : Int.fract ((i:ℝ)*a) + ((j+1:ℕ):ℝ)*a =
      ((i:ℝ)+(j:ℝ)+1)*a - (⌊(i:ℝ)*a⌋:ℝ) := by
    rw [Int.fract]; push_cast; ring
  have ht : Int.fract ((i:ℝ)*a) + (j:ℝ)*a =
      ((i:ℝ)+(j:ℝ))*a - (⌊(i:ℝ)*a⌋:ℝ) := by
    rw [Int.fract]; ring
  unfold carry
  rw [hs, ht, Int.floor_sub_int, Int.floor_sub_int]
  ring

theorem column_carry (a : ℝ) (j M : ℕ) :
    ∑ i in Finset.range M, carry a (Int.fract ((i:ℝ)*a)) j =
      ⌊((M:ℝ)+(j:ℝ))*a⌋ - ⌊(j:ℝ)*a⌋ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, orbit_carry]
    push_cast
    rw [show (M:ℝ) + 1 + (j:ℝ) = (M:ℝ) + (j:ℝ) + 1 by ring]
    ring

theorem column_lower (a : ℝ) (j M : ℕ) (b : Bool) :
    (M:ℝ) * beta a - 1 ≤
      (((∑ i in Finset.range M, err a (Int.fract ((i:ℝ)*a)) j b) : ℤ) : ℝ) := by
  have hlo : (M:ℝ)*a-1 ≤
      (⌊((M:ℝ)+(j:ℝ))*a⌋:ℝ) - (⌊(j:ℝ)*a⌋:ℝ) := by
    linarith [Int.lt_floor_add_one (((M:ℝ)+(j:ℝ))*a), Int.floor_le ((j:ℝ)*a)]
  have hup : (⌊((M:ℝ)+(j:ℝ))*a⌋:ℝ) - (⌊(j:ℝ)*a⌋:ℝ) ≤ (M:ℝ)*a+1 := by
    linarith [Int.floor_le (((M:ℝ)+(j:ℝ))*a), Int.lt_floor_add_one ((j:ℝ)*a)]
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  cases b
  · simp only [err, Bool.false_eq_true, if_false, column_carry, Int.cast_sub]
    have hle : (M:ℝ) * beta a ≤ (M:ℝ)*a := mul_le_mul_of_nonneg_left (min_le_left a (1-a)) hM
    linarith
  · simp only [err, if_true, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, column_carry,
      Int.cast_sub, Int.cast_natCast]
    have hle : (M:ℝ) * beta a ≤ (M:ℝ)*(1-a) :=
      mul_le_mul_of_nonneg_left (min_le_right a (1-a)) hM
    nlinarith

/-- No assumption on the fixed word's periodicity, even though the
true one-label autonomous predictor has a single constant output. -/
theorem arbitrary_word_bound (a : ℝ) (N : ℕ) (w : ℕ → Bool) (D : ℕ)
    (h : ∀ x ∈ Set.Ico (0:ℝ) 1, loss a N w x ≤ (D:ℤ)) :
    R a N ≤ D := by
  apply Nat.ceil_le.mpr
  by_contra! hn
  let δ := (N:ℝ)*beta a - (D:ℝ)
  have hp : 0 < δ := sub_pos.mpr hn
  obtain ⟨M,hM⟩ := exists_nat_gt ((N:ℝ) / δ)
  have hbig := (div_lt_iff hp).mp hM
  have hu : (∑ i in Finset.range M, (loss a N w (Int.fract ((i:ℝ)*a)) : ℝ)) ≤
      (M:ℝ)*(D:ℝ) := by
    calc
      _ ≤ ∑ _i in Finset.range M, (D:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hh := h (Int.fract ((i:ℝ)*a)) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
        exact_mod_cast hh
      _ = _ := by simp
  have hl : (N:ℝ)*((M:ℝ)*beta a-1) ≤
      ∑ i in Finset.range M, (loss a N w (Int.fract ((i:ℝ)*a)) : ℝ) := by
    simp only [loss, Int.cast_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _j in Finset.range N, ((M:ℝ)*beta a-1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => by
        have hh := column_lower a j M (w j)
        simpa only [Int.cast_sum] using hh)
  dsimp [δ] at hbig
  nlinarith

theorem exact_minimax (a : ℝ) (N : ℕ) :
    IsLeast {D : ℕ | ∃ w : ℕ → Bool, ∀ x ∈ Set.Ico (0:ℝ) 1, loss a N w x ≤ (D:ℤ)}
      (R a N) := by
  constructor
  · obtain ⟨b,hb⟩ := majority_bound a N
    exact ⟨fun _ => b,hb⟩
  · rintro D ⟨w,h⟩
    exact arbitrary_word_bound a N w D h

theorem finite_slope_interval {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (N : ℕ) :
    (R a N:ℝ)-1 < (N:ℝ)*beta a ∧ (N:ℝ)*beta a ≤ (R a N:ℝ) := by
  have hβ : 0 ≤ beta a := le_min ha (sub_nonneg.mpr ha')
  constructor
  · have h := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) hβ)
    change (R a N:ℝ) < (N:ℝ)*beta a+1 at h
    linarith
  · exact Nat.le_ceil _

theorem slope_limit {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun N : ℕ => (R a N:ℝ)/(N:ℝ)) atTop (𝓝 (beta a)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g := fun _ => beta a) (h := fun N : ℕ => beta a + 1/(N:ℝ))
  · simpa only [add_zero] using
      ((tendsto_const_nhds (x := beta a)).add tendsto_one_div_atTop_nhds_zero_nat)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
    apply (le_div_iff hp).mpr
    linarith [(finite_slope_interval ha ha' n).2]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
    have hs : (1/(n:ℝ))*n = 1 := div_mul_cancel₀ 1 hp.ne'
    apply (div_le_iff hp).mpr
    rw [add_mul, hs]
    linarith [(finite_slope_interval ha ha' n).1]

theorem sequence_up_to_complement {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (∀ N, R a N = R c N) ↔ a = c ∨ a = 1-c := by
  constructor
  · intro he
    have hb : beta a = beta c := by
      apply tendsto_nhds_unique (slope_limit ha ha')
      simpa only [he] using (slope_limit hc hc')
    unfold beta at hb
    by_cases h₁ : a ≤ 1-a <;> by_cases h₂ : c ≤ 1-c <;>
      simp only [min_def, h₁, h₂, if_true, if_false] at hb <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  · rintro (rfl | h) N
    · rfl
    · rw [h]
      unfold R beta
      rw [show 1-(1-c) = c by ring, min_comm]


open MeasureTheory

noncomputable def phaseLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

theorem phase_law_normalized : phaseLaw Set.univ = 1 := by
  rw [phaseLaw, Measure.restrict_apply_univ, Real.volume_Ico]
  simp

noncomputable instance : IsFiniteMeasure phaseLaw :=
  ⟨by rw [phase_law_normalized]; exact ENNReal.one_lt_top⟩

theorem uniform_floor_average (y : ℝ) :
    Integrable (fun x : ℝ => (⌊x+y⌋:ℝ)) phaseLaw ∧
    (∫ x, (⌊x+y⌋:ℝ) ∂phaseLaw) = y := by
  let s := Set.Ico (1-Int.fract y) 1
  have hs : MeasurableSet s := measurableSet_Ico
  have hr := Int.fract_nonneg y
  have hr' := Int.fract_lt_one y
  have hconst : Integrable (fun _ : ℝ => ((⌊y⌋:ℤ):ℝ)) phaseLaw := integrable_const _
  have hind : Integrable (s.indicator (fun _ : ℝ => (1:ℝ))) phaseLaw :=
    (integrable_const _).indicator hs
  have hconv :
      (fun x => ((⌊y⌋:ℤ):ℝ) + s.indicator (fun _ => (1:ℝ)) x) =ᶠ[ae phaseLaw]
        (fun x : ℝ => (⌊x+y⌋:ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico
      (a := (0:ℝ)) (b := 1))] with x hx
    have he : x+y = (x+Int.fract y) + (⌊y⌋:ℝ) := by rw [Int.fract]; ring
    rw [he, Int.floor_add_int]
    push_cast
    by_cases hb : x ∈ s
    · rw [Set.indicator_of_mem hb]
      have hh : ⌊x+Int.fract y⌋ = 1 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor
        · have hl : 1-Int.fract y ≤ x := hb.1
          linarith
        · linarith [hx.2]
      rw [hh]
      push_cast; ring
    · rw [Set.indicator_of_not_mem hb]
      have hb' : x < 1-Int.fract y := by
        by_contra! ha
        exact hb ⟨ha,hx.2⟩
      have hh : ⌊x+Int.fract y⌋ = 0 := Int.floor_eq_zero_iff.mpr
        ⟨add_nonneg hx.1 hr, by linarith⟩
      rw [hh]
      simp
  refine ⟨(hconst.add hind).congr hconv, ?_⟩
  rw [integral_congr_ae hconv.symm, integral_add hconst hind, integral_const,
    phase_law_normalized, integral_indicator_const _ hs]
  have hsub : s ⊆ Set.Ico (0:ℝ) 1 :=
    Set.Ico_subset_Ico (sub_nonneg.mpr hr'.le) (le_refl _)
  have hvol : phaseLaw s = ENNReal.ofReal (Int.fract y) := by
    rw [phaseLaw, Measure.restrict_apply hs, Set.inter_eq_left.mpr hsub, Real.volume_Ico]
    change ENNReal.ofReal (1-(1-Int.fract y)) = _
    congr 1; ring
  rw [hvol, ENNReal.toReal_ofReal hr]
  simp only [ENNReal.one_toReal, one_smul, smul_eq_mul, mul_one, Int.fract]
  ring

theorem uniform_carry_average (a : ℝ) (j : ℕ) :
    Integrable (fun x => (carry a x j:ℝ)) phaseLaw ∧
    (∫ x, (carry a x j:ℝ) ∂phaseLaw) = a := by
  have h := uniform_floor_average (((j+1:ℕ):ℝ)*a)
  have h' := uniform_floor_average ((j:ℝ)*a)
  simp only [carry, Int.cast_sub]
  refine ⟨h.1.sub h'.1, ?_⟩
  rw [integral_sub h.1 h'.1, h.2, h'.2]
  push_cast
  ring

theorem uniform_error_lower (a : ℝ) (N : ℕ) (w : ℕ → Bool) :
    (N:ℝ)*beta a ≤ ∫ x, (loss a N w x:ℝ) ∂phaseLaw := by
  have hm (j : ℕ) : Integrable (fun x => (err a x j (w j):ℝ)) phaseLaw ∧
      (∫ x, (err a x j (w j):ℝ) ∂phaseLaw) = if w j then 1-a else a := by
    have h := uniform_carry_average a j
    cases hw : w j
    · simpa [hw,err] using h
    · simp only [hw,err,if_true,Int.cast_sub,Int.cast_one]
      refine ⟨(integrable_const _).sub h.1, ?_⟩
      rw [integral_sub (integrable_const _) h.1, h.2, integral_const, phase_law_normalized]
      simp
  simp only [loss, Int.cast_sum]
  rw [integral_finset_sum _ (fun j _ => (hm j).1)]
  calc
    _ = ∑ _j in Finset.range N, beta a := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [(hm j).2]
      cases w j
      · exact min_le_left _ _
      · exact min_le_right _ _


/-- At any finite horizon one cannot identify the slope even up to complement
from all one-label minimax values through that horizon. -/
theorem finite_nonidentification (H : ℕ) :
    ∃ a c : ℝ, Irrational a ∧ Irrational c ∧ 0 < a ∧ a < c ∧ c < 1/2 ∧
      (∀ N ≤ H, R a N = R c N) := by
  let d : ℝ := 1 / (4*((H:ℝ)+1))
  have hH : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have hd0 : 0 < 4*((H:ℝ)+1) := by linarith
  have hd : 0 < d := div_pos (by norm_num) hd0
  have hd' : d < 1/2 := (div_lt_iff hd0).mpr (by linarith)
  obtain ⟨a,ha,ha0,ha1⟩ := exists_irrational_btwn (show (0:ℝ) < d/2 by linarith)
  obtain ⟨c,hc,hc0,hc1⟩ := exists_irrational_btwn (show d/2 < d by linarith)
  have hac : a < c := ha1.trans hc0
  have hc2 : c < 1/2 := hc1.trans hd'
  refine ⟨a,c,ha,hc,ha0,hac,hc2,fun N hN => ?_⟩
  have small (z : ℝ) (hz : 0 < z) (hz' : z < d) (hn : 0 < N) : R z N = 1 := by
    have hβ : beta z = z := min_eq_left (by linarith)
    have hn' : (0:ℝ) < N := by exact_mod_cast hn
    have hNH : (N:ℝ) ≤ H := by exact_mod_cast hN
    have hD : (H:ℝ)*d ≤ 1 := by
      dsimp [d]
      rw [← mul_div_assoc]
      apply (div_le_iff hd0).2
      linarith
    rw [R,hβ]
    apply Nat.le_antisymm
    · apply Nat.ceil_le.mpr
      norm_num
      exact (mul_le_mul hNH hz'.le hz.le hH).trans hD
    · have hp' : 0 < (N:ℝ)*z := mul_pos hn' hz
      exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hp'))
  cases N with
  | zero => simp [R]
  | succ N =>
    rw [small a ha0 (hac.trans hc1) (Nat.succ_pos _), small c (ha0.trans hac) hc1 (Nat.succ_pos _)]

end GSD37.CarryMinimax
