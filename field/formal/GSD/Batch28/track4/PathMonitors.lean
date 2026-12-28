import Mathlib.Probability.BorelCantelli
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace GSD28.PathMonitors
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal BigOperators Matrix

/- Failure mass after exactly n transitions of a killed chain, from each live state.
A live state can already include the finite monitor state. Killed transitions have
zero continuation value; no normalization of a row after killing. -/
def liveTail {ι : Type*} [Fintype ι] (V : Matrix ι ι ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | n+1 => V *ᵥ liveTail V n

theorem live_tail_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (ν : ι → ℝ) (n : ℕ) :
    dotProduct ν (liveTail V n) = dotProduct ν ((V ^ n) *ᵥ (fun _ => 1)) := by
  have h (k : ℕ) : liveTail V k = (V ^ k) *ᵥ (fun _ => 1) := by
    induction k with
    | zero => simp [liveTail]
    | succ k ih => rw [liveTail, ih, Matrix.mulVec_mulVec, pow_succ']
  rw [h]

/- none is the absorbing success state; all nonsuccess product states are tagged some.
This equality needs only the no-return entries, so also holds for every stochastic
kernel satisfying the same condition. -/
theorem absorbing_restriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (Option ι) (Option ι) ℝ) (absorbs : ∀ x, K none (some x) = 0)
    (n : ℕ) :
    (K ^ n) *ᵥ (fun o => o.elim 0 (fun _ => 1)) =
    fun o => o.elim 0 (liveTail (fun x y => K (some x) (some y)) n) := by
  induction n with
  | zero => simp [liveTail]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext o
    cases o with
    | none => simp [Matrix.mulVec, dotProduct, absorbs]
    | some x => simp [Matrix.mulVec, dotProduct, liveTail]

theorem absorbing_false_never_enters (n : ℕ) :
    ((id : Bool → Bool)^[n]) false ≠ true := by simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {s : ℕ → Set Ω} {p : ℝ≥0∞}

theorem iid_block_mass (hs : ∀ i, MeasurableSet (s i)) (hi : iIndepSet s μ)
    (hm : ∀ i, μ (s i) = p) (h : ℕ) :
    μ (⋂ i ∈ Finset.range h, s i) = p ^ h := by
  rw [(iIndepSet_iff_meas_biInter hs).mp hi (Finset.range h)]
  simp [hm]

theorem iid_eventually_hits (hs : ∀ i, MeasurableSet (s i)) (hi : iIndepSet s μ)
    (hm : ∀ i, μ (s i) = p) (hp : 0 < p) : μ (⋃ i, s i) = 1 := by
  have hsum : (∑' i, μ (s i)) = ∞ := by
    simp_rw [hm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  have hh := measure_limsup_eq_one hs hi hsum
  refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
  rw [← hh]
  exact measure_mono (Filter.limsup_le_iSup : Filter.limsup s atTop ≤ ⨆ i, s i)

theorem equal_one_time_distinct_hit (hs : ∀ i, MeasurableSet (s i)) (hi : iIndepSet s μ)
    (hm : ∀ i, μ (s i) = p) (hp : 0 < p) (hp' : p < 1) :
    (∀ i, μ (s 0) = μ (s i)) ∧
    μ (⋃ _ : ℕ, s 0) < μ (⋃ i, s i) := by
  constructor
  · intro i; rw [hm, hm]
  · rw [Set.iUnion_const, iid_eventually_hits hs hi hm hp, hm]; exact hp'

/- A wholly finite witness needs no assumption that an infinite iid process has
already been supplied: sample one of the two starts uniformly. -/
def alternating (n : ℕ) (w : Bool) : Bool := if n % 2 = 0 then w else !w

def goodStarts (f : Bool → Bool) : ℕ :=
  (if f false then 1 else 0) + (if f true then 1 else 0)

theorem finite_persistence_witness :
    (∀ n, goodStarts (alternating n) = goodStarts id) ∧
    goodStarts (fun w => w && w) = 1 ∧
    goodStarts (fun w => alternating 0 w && alternating 1 w) = 0 := by
  refine ⟨?_, rfl, rfl⟩
  intro n
  by_cases h : n % 2 = 0 <;> simp [goodStarts, alternating, h]

/- The failure set itself is the latent bit tuple. A coordinate can be toggled
without changing observations made on a panel omitting that coordinate. -/
def flip {α : Type*} [DecidableEq α] (j : α) (x : Finset α) : Finset α :=
  if j ∈ x then x.erase j else insert j x

private theorem self_flip {α : Type*} [DecidableEq α] (j : α) (x : Finset α) :
    flip j (flip j x) = x := by
  by_cases h : j ∈ x <;> simp [flip, h]

private theorem flip_panel {α : Type*} [DecidableEq α] (j : α) (x panel : Finset α)
    (hj : j ∉ panel) : flip j x ∩ panel = x ∩ panel := by
  ext i
  by_cases e : i = j
  · subst i; simp [hj]
  · by_cases h : j ∈ x <;> simp [flip, h, e]

private theorem flip_parity {α : Type*} [DecidableEq α] (j : α) (x : Finset α) :
    (flip j x).card % 2 = 1 - x.card % 2 := by
  by_cases h : j ∈ x
  · have hx := Finset.card_pos.mpr ⟨j,h⟩
    rw [flip, if_pos h, Finset.card_erase_of_mem h]
    omega
  · rw [flip, if_neg h, Finset.card_insert_of_not_mem h]
    omega

def fibre {α : Type*} [Fintype α] [DecidableEq α]
    (panel observed : Finset α) (r : ℕ) : Finset (Finset α) :=
  Finset.univ.filter (fun x => x ∩ panel = observed ∧ x.card % 2 = r)

theorem parity_fibre_pairing {α : Type*} [Fintype α] [DecidableEq α]
    (j : α) (panel observed : Finset α) (hj : j ∉ panel) :
    (fibre panel observed 0).card = (fibre panel observed 1).card := by
  apply Finset.card_bij' (fun x _ => flip j x) (fun x _ => flip j x)
  · intro x hx
    simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp [flip_panel j x panel hj, flip_parity, hx]
  · intro x hx
    simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp [flip_panel j x panel hj, flip_parity, hx]
  · intro x _; exact self_flip j x
  · intro x _; exact self_flip j x

theorem size_each_parity (k : ℕ) :
    (fibre (∅ : Finset (Fin (k+1))) ∅ 0).card = 2 ^ k ∧
    (fibre (∅ : Finset (Fin (k+1))) ∅ 1).card = 2 ^ k := by
  let U := (Finset.univ : Finset (Finset (Fin (k+1))))
  have both := Finset.filter_card_add_filter_neg_card_eq_card
    (s := U) (fun x : Finset (Fin (k+1)) => x.card % 2 = 0)
  have hn (x : Finset (Fin (k+1))) : (¬x.card % 2 = 0) ↔ x.card % 2 = 1 := by omega
  have hs : (fibre (∅ : Finset (Fin (k+1))) ∅ 0).card +
      (fibre (∅ : Finset (Fin (k+1))) ∅ 1).card = 2^(k+1) := by
    simpa [fibre, U, hn, Fintype.card_finset] using both
  have he := parity_fibre_pairing (0 : Fin (k+1)) ∅ ∅ (by simp)
  rw [pow_succ] at hs
  omega

/- Exact uniform-law probabilities; r=0 gives the even law and r=1 the odd law. -/
noncomputable def prob {k : ℕ} (panel observed : Finset (Fin (k+1))) (r : ℕ) : ℝ≥0∞ :=
  ((fibre panel observed r).card : ℝ≥0∞) /
    ((fibre (∅ : Finset (Fin (k+1))) ∅ r).card : ℝ≥0∞)

theorem proper_panel_same_law {k : ℕ} (panel observed : Finset (Fin (k+1)))
    (proper : panel ≠ Finset.univ) : prob panel observed 0 = prob panel observed 1 := by
  obtain ⟨j,hj⟩ : ∃ j, j ∉ panel := by
    by_contra! h
    exact proper (Finset.eq_univ_of_forall h)
  rw [prob, prob, parity_fibre_pairing j panel observed hj, (size_each_parity k).1,
    (size_each_parity k).2]

theorem all_pass_probabilities (k : ℕ) :
    prob (Finset.univ : Finset (Fin (k+1))) ∅ 0 = 1 / (2 : ℝ≥0∞)^k ∧
    prob (Finset.univ : Finset (Fin (k+1))) ∅ 1 = 0 := by
  have he : fibre (Finset.univ : Finset (Fin (k+1))) ∅ 0 = {∅} := by
    ext x; simp [fibre]; rintro rfl; simp
  have ho : fibre (Finset.univ : Finset (Fin (k+1))) ∅ 1 = ∅ := by
    ext x; simp [fibre]; rintro rfl; simp
  simp [prob, he, ho, size_each_parity]

theorem parity_draws_eventually_differ {a b : ℕ → Set Ω} (k : ℕ)
    (ha : ∀ i, MeasurableSet (a i)) (hi : iIndepSet a μ)
    (hea : ∀ i, μ (a i) = prob (Finset.univ : Finset (Fin (k+1))) ∅ 0)
    (hob : ∀ i, μ (b i) = prob (Finset.univ : Finset (Fin (k+1))) ∅ 1) :
    μ (⋃ i, a i) = 1 ∧ μ (⋃ i, b i) = 0 := by
  constructor
  · apply iid_eventually_hits ha hi hea
    rw [(all_pass_probabilities k).1]
    apply ENNReal.div_pos one_ne_zero
    exact ENNReal.pow_ne_top (by norm_num)
  · apply measure_iUnion_null
    intro i; rw [hob, (all_pass_probabilities k).2]

end GSD28.PathMonitors
