import Mathlib.Tactic

namespace GSD21.IntegerController

open scoped BigOperators

/-- One tick plus the rounded-down residual ideal share. -/
noncomputable def baseTicks (K : ℕ) (r : ℝ) : ℕ := 1 + ⌊(K : ℝ) * r⌋₊

/-- Reserving one tick per edge and flooring residual shares stays within
budget. All leftover ticks go to any one specified edge; all shares still
dominate the fraction (N-m)/N of their ideal value. -/
theorem exists_budgeted_ticks {E : Type*} [Fintype E] (e : E) (N : ℕ)
    (hN : Fintype.card E < N) (r : E → ℝ) (hn : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    ∃ n : E → ℕ, (∑ i, n i) = N ∧ (∀ i, 1 ≤ n i) ∧
      ∀ i, (((N - Fintype.card E : ℕ) : ℝ) / N) * r i ≤ (n i : ℝ) / N := by
  classical
  let m := Fintype.card E
  let K := N - m
  let b : E → ℕ := fun i => baseTicks K (r i)
  have hKN : m + K = N := by dsimp [K,m]; omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hfloor : ∀ i, (⌊(K : ℝ) * r i⌋₊ : ℝ) ≤ (K : ℝ) * r i :=
    fun i => Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hn i))
  have htotal : (∑ i, ((⌊(K : ℝ) * r i⌋₊ : ℕ) : ℝ)) ≤ K := by
    calc
      _ ≤ ∑ i, (K : ℝ) * r i := Finset.sum_le_sum fun i _ => hfloor i
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  have htotal' : (∑ i, ⌊(K : ℝ) * r i⌋₊) ≤ K := by exact_mod_cast htotal
  have hb : (∑ i, b i) ≤ N := by
    simpa [b,baseTicks,Finset.sum_add_distrib, ← hKN] using Nat.add_le_add_left htotal' m
  let rem := N - ∑ i, b i
  let n : E → ℕ := fun i => b i + if i = e then rem else 0
  have hnb : ∀ i, b i ≤ n i := fun i => Nat.le_add_right _ _
  refine ⟨n, ?_, ?_, ?_⟩
  · simp [n, Finset.sum_add_distrib, rem, Nat.add_sub_of_le hb]
  · intro i
    exact le_trans (Nat.le_add_right 1 _) (hnb i)
  · intro i
    have hbase : (K : ℝ) * r i ≤ (b i : ℝ) := by
      have h := Nat.lt_floor_add_one ((K : ℝ) * r i)
      dsimp [b,baseTicks]
      push_cast
      linarith
    have hcap : (b i : ℝ) ≤ n i := by exact_mod_cast hnb i
    calc
      _ = ((K : ℝ) * r i) / N := by ring
      _ ≤ _ := (div_le_div_right hN').2 (hbase.trans hcap)

/-- Any scaled domination of ideal allocations bounds a fixed flow's cost.
A zero ideal share must carry zero squared priced flow. -/
theorem fixed_flow_cost_cap {E : Type*} [Fintype E] (x r s : E → ℝ) (d : ℝ)
    (hd : 0 < d) (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, 0 ≤ r i)
    (hz : ∀ i, r i = 0 → x i = 0) (_hs : ∀ i, 0 < s i) (hdom : ∀ i, d * r i ≤ s i) :
    (∑ i, x i / s i) ≤ (∑ i, x i / r i) / d := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : r i = 0
  · simp [hz i h]
  · have hp := lt_of_le_of_ne (hr i) (Ne.symm h)
    rw [div_div]
    exact div_le_div_of_nonneg_left (hx i) (mul_pos hp hd) (by simpa [mul_comm] using hdom i)

/-- Direct existence statement for the rounded fixed-flow energy. Sparse
ideal allocations are permitted, provided unused edges carry no flow. -/
theorem exists_rounded_cost_cap {E : Type*} [Fintype E] (e : E) (N : ℕ)
    (hN : Fintype.card E < N) (r x : E → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hsum : ∑ i, r i = 1) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, r i = 0 → x i = 0) :
    ∃ n : E → ℕ, (∑ i, n i) = N ∧ (∀ i, 1 ≤ n i) ∧
      (∑ i, x i / ((n i : ℝ) / N)) ≤ (∑ i, x i / r i) / (1 - (Fintype.card E : ℝ) / N) := by
  obtain ⟨n, hsum', hmin, hdom⟩ := exists_budgeted_ticks e N hN r hr hsum
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hsc : (((N - Fintype.card E : ℕ) : ℝ) / N) = 1 - (Fintype.card E : ℝ) / N := by
    rw [Nat.cast_sub hN.le]
    field_simp [hNp.ne']
  have hscpos : (0 : ℝ) < ((N - Fintype.card E : ℕ) : ℝ) / N :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hN)) hNp
  refine ⟨n, hsum', hmin, ?_⟩
  rw [← hsc]
  exact fixed_flow_cost_cap x r (fun i => (n i : ℝ) / N) _ hscpos hx hr hz
    (fun i => div_pos (Nat.cast_pos.mpr (hmin i)) hNp) hdom

/-- The resolution threshold is sufficient for the multiplicative slack
1+ε. The tick counts are expressed here as reals after coercion. -/
theorem resolution_threshold {m N ε : ℝ} (hm : 0 ≤ m) (hN : m < N) (hε : 0 < ε)
    (h : m * (1 + 1/ε) ≤ N) : 1 / ((N - m)/N) ≤ 1 + ε := by
  have hNp : 0 < N := lt_of_le_of_lt hm hN
  apply (div_le_iff (div_pos (sub_pos.mpr hN) hNp)).2
  have hh : m * (ε + 1) ≤ N * ε := by
    calc
      _ = (m * (1 + 1 / ε)) * ε := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h hε.le
  rw [← mul_div_assoc]
  apply (le_div_iff hNp).2
  nlinarith

end GSD21.IntegerController
