import Mathlib.Tactic

namespace GSD11.ParityWeights

/-- Signed sum over all binary outcomes; recursively visit both branches. -/
def signedSum : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (a,b)::fs => a * signedSum fs - b * signedSum fs

theorem product_factor (fs : List (ℝ × ℝ)) :
    signedSum fs = (fs.map (fun p => p.1 - p.2)).prod := by
  induction fs with
  | nil => simp [signedSum]
  | cons x xs ih => rcases x with ⟨a,b⟩; simp [signedSum,ih,sub_mul]

theorem product_bound (fs : List (ℝ × ℝ))
    (h : ∀ p ∈ fs, p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1) :
    |signedSum fs| ≤ 1 := by
  induction fs with
  | nil => simp [signedSum]
  | cons x xs ih =>
    obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := h x (List.mem_cons_self _ _)
    have htail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hdiff : |x.1 - x.2| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    rcases x with ⟨a,b⟩
    rw [signedSum,← sub_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)).trans (by simpa using htail)

theorem interior_atom_floor (N μ t : ℝ) (hN : 0 < N) :
    (μ ≤ (1+t)/N ∧ μ ≤ (1-t)/N) ↔ |t| ≤ 1-N*μ := by
  rw [le_div_iff hN,le_div_iff hN,abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith [mul_comm N μ]

theorem atomic_attainment (g : ℕ) :
    signedSum (List.replicate g ((1,0) : ℝ × ℝ)) = 1 := by
  induction g with
  | zero => simp [signedSum]
  | succ n ih => simp [List.replicate_succ,signedSum,ih]

end GSD11.ParityWeights
