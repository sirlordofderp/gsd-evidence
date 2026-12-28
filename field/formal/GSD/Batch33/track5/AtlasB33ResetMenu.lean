import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A finite menu of exact, constant resets. The unit of the horizon is one
abstract input tick; no physical timing or calibration channel is present.
This file derives the profile and the genuine log-rate limits from the
least admissible incoming-label update. It does not postulate either limit. -/
namespace GSD33.ResetMenu
open Filter
open scoped Topology BigOperators

variable {n : ℕ}

def total (w : Fin n → ℕ) : ℕ := ∑ i, w i

/-- Weighted preimage of color x under the constant command a. -/
def incoming (w : Fin n → ℕ) (a x : Fin n) : ℕ :=
  ∑ i, if a = x then w i else 0

def update (s : Finset (Fin n)) (w : Fin n → ℕ) (x : Fin n) : ℕ :=
  if x ∈ s then total w else w x

/-- The least reservation covering both the old label and the preimages for
each enabled command individually. Distinct commands do not add their loads. -/
theorem least_reservation (s : Finset (Fin n)) (w : Fin n → ℕ) (x : Fin n) (v : ℕ) :
    update s w x ≤ v ↔ w x ≤ v ∧ ∀ a ∈ s, incoming w a x ≤ v := by
  have le_total : w x ≤ total w :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) (Finset.mem_univ x)
  by_cases h : x ∈ s
  · simp only [update, if_pos h]
    constructor
    · intro hv
      refine ⟨le_trans le_total hv, fun a _ => ?_⟩
      by_cases e : a = x
      · simpa [incoming,e,total] using hv
      · simp [incoming,e]
    · intro hv
      simpa [incoming,total] using hv.2 x h
  · simp only [update, if_neg h]
    constructor
    · intro hv
      refine ⟨hv,fun a ha => ?_⟩
      have ne : a ≠ x := fun e => h (e ▸ ha)
      simp [incoming,ne]
    · exact And.left

def counts (s : Finset (Fin n)) : ℕ → Fin n → ℕ
  | 0 => fun _ => 1
  | h+1 => update s (counts s h)

def dimension (s : Finset (Fin n)) (h : ℕ) := total (counts s h)

theorem inactive_stays_one {s : Finset (Fin n)} {x : Fin n} (hx : x ∉ s) (h : ℕ) :
    counts s h x = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simpa [counts,update,hx] using ih

theorem per_color (s : Finset (Fin n)) (x : Fin n) (h : ℕ) :
    counts s (h+1) x = if x ∈ s then dimension s h else 1 := by
  by_cases hx : x ∈ s
  · simp [counts,hx,update,dimension]
  · simp [counts,hx,update,inactive_stays_one hx]

theorem initial_dimension (s : Finset (Fin n)) : dimension s 0 = n := by
  simp [dimension,total,counts]

theorem dimension_succ (s : Finset (Fin n)) (h : ℕ) :
    dimension s (h+1) = n - s.card + s.card * dimension s h := by
  change ∑ x : Fin n, counts s (h+1) x = _
  rw [← Finset.sum_add_sum_compl s]
  have a : (∑ x ∈ s, counts s (h+1) x) = s.card * dimension s h := by
    calc
      _ = ∑ _x ∈ s, dimension s h :=
        Finset.sum_congr rfl (fun x hx => by rw [per_color,if_pos hx])
      _ = _ := by simp
  have b : (∑ x ∈ sᶜ, counts s (h+1) x) = n - s.card := by
    calc
      _ = ∑ _x ∈ sᶜ, 1 :=
        Finset.sum_congr rfl (fun x hx => inactive_stays_one (Finset.mem_compl.mp hx) _)
      _ = _ := by simp [Finset.card_compl]
  rw [a,b,Nat.add_comm]

theorem singleton_linear (s : Finset (Fin n)) (hs : s.card = 1) (h : ℕ) :
    dimension s h = n + h*(n-1) := by
  induction h with
  | zero => simp [initial_dimension]
  | succ h ih => rw [dimension_succ, hs, one_mul, ih, Nat.succ_mul]; omega

/-- Strictly branching case: positive geometric lower and upper envelopes. -/
theorem geometric_bounds (s : Finset (Fin n)) (hs : 2 ≤ s.card) (h : ℕ) :
    s.card^h ≤ dimension s h ∧
    dimension s h + (n - s.card) ≤ (n + (n-s.card))*s.card^h := by
  have hn : s.card ≤ n := by simpa using s.card_le_univ
  induction h with
  | zero => simp only [pow_zero,initial_dimension,mul_one,le_refl,and_true]; omega
  | succ h ih =>
    rw [dimension_succ,pow_succ]
    constructor
    · calc
        _ ≤ dimension s h*s.card := Nat.mul_le_mul_right _ ih.1
        _ ≤ _ := by rw [Nat.mul_comm]; omega
    · calc
        n - s.card + s.card * dimension s h + (n-s.card)
             ≤ s.card * (dimension s h + (n-s.card)) := by
                have t := Nat.mul_le_mul_right (n-s.card) hs
                rw [Nat.mul_add]; omega
        _ ≤ s.card * ((n+(n-s.card))*s.card^h) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by ac_rfl

/-- The logarithm of the carrier-label count divided by the number of ticks. -/
noncomputable def rate (s : Finset (Fin n)) (h : ℕ) : ℝ :=
  Real.logb 2 (dimension s h) / (h:ℝ)

private theorem log_base_conversion (s : Finset (Fin n)) (h : ℕ) :
    rate s h = (Real.log (dimension s h)/(h:ℝ))/Real.log 2 := by
  simp [rate,Real.logb,div_div, mul_comm]

theorem branching_log_rate (s : Finset (Fin n)) (hs : 2 ≤ s.card) :
    Tendsto (rate s) atTop (𝓝 (Real.logb 2 s.card)) := by
  let K := n+(n-s.card)
  have hn : s.card ≤ n := by simpa using s.card_le_univ
  have hk : 0 < K := by dsimp [K]; omega
  have hb : (0:ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have hK : (0:ℝ) < K := by exact_mod_cast hk
  have hC := tendsto_const_div_atTop_nhds_zero_nat (Real.log K)
  have hu : Tendsto (fun h : ℕ => Real.log K/(h:ℝ)+ Real.log s.card)
       atTop (𝓝 (Real.log s.card)) := by
    simpa using hC.add (tendsto_const_nhds (x := Real.log s.card))
  have hlog : Tendsto (fun h : ℕ => Real.log (dimension s h)/(h:ℝ))
       atTop (𝓝 (Real.log s.card)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
      have hr : (0:ℝ) < h := by exact_mod_cast hh
      have hl : (s.card:ℝ)^h ≤ dimension s h := by exact_mod_cast (geometric_bounds s hs h).1
      have L := Real.log_le_log (pow_pos hb h) hl
      rw [Real.log_pow] at L
      exact (le_div_iff hr).2 (by linarith)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
      have hr : (0:ℝ) < h := by exact_mod_cast hh
      have B := geometric_bounds s hs h
      have hd : (0:ℝ) < dimension s h := by
        have lt : 0 < dimension s h := lt_of_lt_of_le (pow_pos (by omega : 0 < s.card) h) B.1
        exact_mod_cast lt
      have up : (dimension s h:ℝ) ≤ (K:ℝ)*(s.card:ℝ)^h := by
        exact_mod_cast (le_trans (Nat.le_add_right _ _) B.2)
      have L := Real.log_le_log hd up
      rw [Real.log_mul hK.ne' (pow_pos hb h).ne',Real.log_pow] at L
      apply (div_le_iff hr).2
      rw [add_mul,div_mul_cancel₀ _ hr.ne']
      linarith
  simpa only [←log_base_conversion,Real.logb] using hlog.div_const (Real.log 2)

theorem singleton_log_rate (s : Finset (Fin n)) (hs : s.card = 1) :
    Tendsto (rate s) atTop (𝓝 0) := by
  have hn : s.card ≤ n := by simpa using s.card_le_univ
  have ha : 0 < n := by omega
  have hlog1 : Tendsto (fun h : ℕ => Real.log (h:ℝ)/(h:ℝ)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hconst := tendsto_const_div_atTop_nhds_zero_nat (Real.log (2*(n:ℝ)))
  have hu : Tendsto (fun h : ℕ => Real.log (2*(n:ℝ))/(h:ℝ)+Real.log (h:ℝ)/(h:ℝ))
       atTop (𝓝 0) := by simpa using hconst.add hlog1
  have hlog : Tendsto (fun h : ℕ => Real.log (dimension s h)/(h:ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact eventually_of_forall (fun h => by
        have d : 1 ≤ dimension s h := by rw [singleton_linear s hs h]; exact le_trans ha (Nat.le_add_right _ _)
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast d)) (Nat.cast_nonneg _))
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
      have hr : (0:ℝ) < h := by exact_mod_cast hh
      have dd : n ≤ dimension s h := by rw [singleton_linear s hs h]; exact Nat.le_add_right _ _
      have upNat : dimension s h ≤ 2*n*h := by
        rw [singleton_linear s hs h]
        have h1 := Nat.mul_le_mul_right n (show 1 ≤ h by omega)
        have h2 := Nat.mul_le_mul_left h (Nat.sub_le n 1)
        nlinarith
      have up : (dimension s h:ℝ) ≤ (2*(n:ℝ))*(h:ℝ) := by exact_mod_cast upNat
      have dpos : (0:ℝ) < dimension s h := by exact_mod_cast lt_of_lt_of_le ha dd
      have L := Real.log_le_log dpos up
      rw [Real.log_mul (by positivity) hr.ne'] at L
      rw [← add_div]
      exact div_le_div_of_nonneg_right L hr.le
  simpa only [←log_base_conversion,zero_div] using hlog.div_const (Real.log 2)

end GSD33.ResetMenu
