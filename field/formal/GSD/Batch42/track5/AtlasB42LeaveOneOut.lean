import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform

/-! BRG-077: leave-one-out threshold observations and optimal risk of a
stored count for one fixed, named query on independent fair bits. -/
namespace GSD42.LeaveOneOut
open Finset
open scoped BigOperators

abbrev Bits (n : ℕ) := Finset (Fin n)

def thresholds (n : ℕ) : Finset ℕ := Icc 1 (n-1)

def query {n : ℕ} (x : Bits n) (i : Fin n) (t : ℕ) : Bool :=
  decide (t ≤ (x.erase i).card)

def bit {n : ℕ} (x : Bits n) (i : Fin n) : ℕ := if i ∈ x then 1 else 0

theorem erased_count {n : ℕ} (x : Bits n) (i : Fin n) :
    (x.erase i).card + bit x i = x.card := by
  by_cases h : i ∈ x
  · simp only [bit, h, if_true, card_erase_of_mem h]
    have hp := card_pos.mpr ⟨i,h⟩
    omega
  · simp [bit, h, erase_eq_of_not_mem h]

theorem threshold_row_sum {n : ℕ} (x : Bits n) (i : Fin n) :
    (∑ t ∈ thresholds n, if query x i t then (1:ℕ) else 0) = (x.erase i).card := by
  have hs : x.erase i ⊆ (univ : Bits n).erase i := by
    intro j hj
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ _⟩
  have hb : (x.erase i).card ≤ n-1 :=
    (card_le_card hs).trans_eq (by simp)
  simp only [query, decide_eq_true_eq]
  rw [← sum_filter]
  have he : (thresholds n).filter (fun t => t ≤ (x.erase i).card) =
      Icc 1 (x.erase i).card := by
    ext t
    simp only [thresholds, mem_filter, mem_Icc]
    omega
  rw [he, sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

theorem raw_count_from_erased {n : ℕ} (hn : 1 ≤ n) (x : Bits n) :
    ∑ i : Fin n, (x.erase i).card = (n-1) * x.card := by
  have hbit : ∑ i : Fin n, bit x i = x.card := by
    unfold bit
    rw [← sum_filter]
    simp
  have h : (∑ i : Fin n, ((x.erase i).card + bit x i)) = ∑ _i : Fin n, x.card :=
    sum_congr rfl (fun i _ => erased_count x i)
  rw [sum_add_distrib, hbit, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h
  have hh := Nat.add_mul (n-1) 1 x.card
  rw [show n-1+1=n by omega, one_mul] at hh
  omega

theorem exact_table_injective {n : ℕ} (hn : 2 ≤ n) {x y : Bits n}
    (he : ∀ i t, t ∈ thresholds n → query x i t = query y i t) : x = y := by
  have hi (i : Fin n) : (x.erase i).card = (y.erase i).card := by
    rw [← threshold_row_sum x, ← threshold_row_sum y]
    exact sum_congr rfl (fun t ht => by rw [he i t ht])
  have h : (∑ i : Fin n, (x.erase i).card) = ∑ i : Fin n, (y.erase i).card :=
    sum_congr rfl (fun i _ => hi i)
  rw [raw_count_from_erased (by omega) x, raw_count_from_erased (by omega) y] at h
  have hs : x.card = y.card :=
    Nat.eq_of_mul_eq_mul_left (show 0 < n-1 by omega) h
  ext i
  have hb : bit x i = bit y i := by
    have h1 := erased_count x i
    have h2 := erased_count y i
    rw [hi i, hs] at h1
    omega
  by_cases h : i ∈ x <;> by_cases h' : i ∈ y <;> simp_all [bit]

def slice (n t : ℕ) : Finset (Bits n) := univ.filter (fun x => x.card = t)

def present (n t : ℕ) (i : Fin n) := (slice n t).filter (fun x => i ∈ x)

def absent (n t : ℕ) (i : Fin n) := (slice n t).filter (fun x => i ∉ x)

theorem slice_split (n t : ℕ) (i : Fin n) :
    (present n t i).card + (absent n t i).card = (slice n t).card :=
  filter_card_add_filter_neg_card_eq_card (fun x => i ∈ x)

theorem equal_coordinate_counts (n t : ℕ) (i j : Fin n) :
    (present n t i).card = (present n t j).card := by
  classical
  let e : Fin n ≃ Fin n := Equiv.swap i j
  have eij : e i = j := Equiv.swap_apply_left _ _
  let g := e.finsetCongr
  have h (x : Bits n) : g x ∈ present n t j ↔ x ∈ present n t i := by
    simp only [present, slice, mem_filter, mem_univ, true_and]
    change (x.map e.toEmbedding).card = t ∧ j ∈ x.map e.toEmbedding ↔ x.card = t ∧ i ∈ x
    rw [card_map, ← eij]
    simp
  exact Finset.card_bij' (s := present n t i) (t := present n t j)
    (fun x _ => g x) (fun y _ => g.symm y)
    (fun x hx => (h x).2 hx)
    (fun y hy => (h _).1 (by simpa only [Equiv.apply_symm_apply] using hy))
    (fun x _ => g.symm_apply_apply x) (fun y _ => g.apply_symm_apply y)

theorem conditional_count_identity (n t : ℕ) (i : Fin n) :
    n * (present n t i).card = t * (slice n t).card := by
  calc
    _ = ∑ j : Fin n, (present n t j).card := by
      rw [show (∑ j : Fin n, (present n t j).card) =
        ∑ _j : Fin n, (present n t i).card from sum_congr rfl
          (fun j _ => equal_coordinate_counts n t j i)]
      simp
    _ = ∑ j : Fin n, ∑ x ∈ slice n t, if j ∈ x then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp [present]
    _ = ∑ x ∈ slice n t, ∑ j : Fin n, if j ∈ x then (1:ℕ) else 0 := sum_comm
    _ = _ := by
      have h (x : Bits n) (hx : x ∈ slice n t) :
          (∑ j : Fin n, if j ∈ x then (1:ℕ) else 0) = t := by
        rw [← sum_filter]
        simpa only [filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one] using
          (mem_filter.mp hx).2
      rw [show (∑ x ∈ slice n t, ∑ j : Fin n, if j ∈ x then (1:ℕ) else 0) =
        ∑ _x ∈ slice n t, t from sum_congr rfl h]
      simp [Nat.mul_comm]


theorem query_on_slice {n : ℕ} (x : Bits n) (i : Fin n) (t : ℕ) (h : x.card = t) :
    query x i t = !(decide (i ∈ x)) := by
  have he := erased_count x i
  by_cases hb : i ∈ x
  · have hn : ¬ t ≤ (x.erase i).card := by simp only [bit,hb,if_true,h] at he; omega
    simp only [query, decide_eq_false hn, decide_eq_true hb, Bool.not_true]
  · simp [query,erase_eq_of_not_mem hb,h,hb]

theorem query_off_slice {n : ℕ} (x : Bits n) (i : Fin n) (t : ℕ) (h : x.card ≠ t) :
    query x i t = decide (t < x.card) := by
  have he := erased_count x i
  unfold query
  by_cases hb : i ∈ x
  · simp only [bit,hb,if_true] at he
    have hr : t ≤ (x.erase i).card ↔ t < x.card := by omega
    simp [hr]
  · have hr : t ≤ (x.erase i).card ↔ t < x.card := by
      rw [erase_eq_of_not_mem hb]; omega
    simp [hr]

def mistakes {n : ℕ} (i : Fin n) (t : ℕ) (d : ℕ → Bool) : Finset (Bits n) :=
  univ.filter (fun x => d x.card ≠ query x i t)

theorem slice_mistakes {n : ℕ} (i : Fin n) (t : ℕ) (d : ℕ → Bool) :
    (mistakes i t d).filter (fun x => x.card = t) =
      if d t then present n t i else absent n t i := by
  ext x
  by_cases ht : x.card = t
  · simp only [mistakes, present, absent, slice, mem_filter, mem_univ, true_and, ht]
    rw [query_on_slice x i t ht]
    cases hd : d t <;> by_cases hb : i ∈ x <;> simp [hd,hb,ht]
  · cases hd : d t <;> simp [mistakes,present,absent,slice,ht,hd]

def best {n : ℕ} (i : Fin n) (t s : ℕ) : Bool :=
  if s = t then decide ((present n t i).card ≤ (absent n t i).card) else decide (t < s)

theorem minimum_count {n : ℕ} (i : Fin n) (t : ℕ) :
    (mistakes i t (best i t)).card = min (present n t i).card (absent n t i).card ∧
    ∀ d : ℕ → Bool, min (present n t i).card (absent n t i).card ≤ (mistakes i t d).card := by
  constructor
  · have hf : mistakes i t (best i t) = (mistakes i t (best i t)).filter (fun x => x.card = t) := by
      ext x
      simp only [mem_filter]
      constructor
      · intro hx
        refine ⟨hx,?_⟩
        by_contra! hn
        have hh := (mem_filter.mp hx).2
        rw [query_off_slice x i t hn] at hh
        simp [best,hn] at hh
      · exact And.left
    rw [hf,slice_mistakes]
    by_cases hh : (present n t i).card ≤ (absent n t i).card
    · simp [best,hh,min_eq_left hh]
    · simp [best,hh,min_eq_right (le_of_not_ge hh)]
  · intro d
    have h := card_le_card (filter_subset (fun x : Bits n => x.card = t) (mistakes i t d))
    rw [slice_mistakes] at h
    cases hd : d t
    · exact (min_le_right _ _).trans (by simpa only [hd,Bool.false_eq_true,if_false] using h)
    · exact (min_le_left _ _).trans (by simpa only [hd,if_true] using h)

noncomputable def probability {n : ℕ} (F : Finset (Bits n)) : ℝ :=
  (F.card:ℝ) / (2:ℝ)^n

open MeasureTheory

local instance (n : ℕ) : MeasurableSpace (Bits n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Bits n) := ⟨fun _ => trivial⟩

/-- Every complete bit vector has the uniform fair product weight 2⁻ⁿ.
This connects the cardinality ratio to an actual probability measure. -/
theorem uniform_fair_probability {n : ℕ} (F : Finset (Bits n)) :
    (PMF.uniformOfFintype (Bits n)).toMeasure (↑F : Set (Bits n)) =
      ENNReal.ofReal (probability F) := by
  rw [PMF.toMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_finset, Fintype.card_fin,
    sum_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [probability, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [ENNReal.div_eq_inv_mul, mul_comm]

theorem slice_count_formula {n : ℕ} (i : Fin n) (t : ℕ) :
    ((present n t i).card:ℝ) = ((slice n t).card:ℝ)*((t:ℝ)/(n:ℝ)) ∧
    ((absent n t i).card:ℝ) = ((slice n t).card:ℝ)*(1-(t:ℝ)/(n:ℝ)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  have hc : (n:ℝ)*((present n t i).card:ℝ) = (t:ℝ)*((slice n t).card:ℝ) := by
    exact_mod_cast conditional_count_identity n t i
  have hp : ((present n t i).card:ℝ) = ((slice n t).card:ℝ)*((t:ℝ)/(n:ℝ)) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff hn).2 (by nlinarith)
  refine ⟨hp,?_⟩
  have hs : ((present n t i).card:ℝ)+((absent n t i).card:ℝ)=((slice n t).card:ℝ) := by
    exact_mod_cast slice_split n t i
  nlinarith

theorem optimal_fixed_query_risk {n : ℕ} (i : Fin n) (t : ℕ) :
    IsLeast {p : ℝ | ∃ d : ℕ → Bool, probability (mistakes i t d) = p}
      (probability (slice n t) * min ((t:ℝ)/(n:ℝ)) (1-(t:ℝ)/(n:ℝ))) := by
  have h := minimum_count i t
  have hr : ((min (present n t i).card (absent n t i).card : ℕ):ℝ) / (2:ℝ)^n =
      probability (slice n t) * min ((t:ℝ)/(n:ℝ)) (1-(t:ℝ)/(n:ℝ)) := by
    have hs := slice_count_formula i t
    rw [Nat.cast_min, hs.1,hs.2,
      ← mul_min_of_nonneg _ _ (show (0:ℝ) ≤ (slice n t).card from Nat.cast_nonneg _)]
    unfold probability
    ring
  constructor
  · refine ⟨best i t,?_⟩
    simp only [probability, h.1] at *
    exact hr
  · rintro p ⟨d,rfl⟩
    rw [←hr]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2 d) (by positivity)

/-- A finite seed independent of the bit vector only mixes fixed-query risks. -/
theorem independent_seed_no_gain {n : ℕ} (i : Fin n) (t : ℕ)
    {B : Type*} [Fintype B] (weights : B → ℝ) (hw : ∀ b, 0 ≤ weights b)
    (h1 : ∑ b, weights b = 1) (d : B → ℕ → Bool) :
    probability (slice n t) * min ((t:ℝ)/(n:ℝ)) (1-(t:ℝ)/(n:ℝ)) ≤
      ∑ b, weights b * probability (mistakes i t (d b)) := by
  let lo := probability (slice n t) * min ((t:ℝ)/(n:ℝ)) (1-(t:ℝ)/(n:ℝ))
  have hlo (b : B) : lo ≤ probability (mistakes i t (d b)) :=
    (optimal_fixed_query_risk i t).2 ⟨d b,rfl⟩
  calc
    _ = ∑ b, weights b * lo := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hlo b) (hw b))

end GSD42.LeaveOneOut
