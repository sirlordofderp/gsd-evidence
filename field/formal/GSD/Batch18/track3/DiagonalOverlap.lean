import Mathlib.Tactic

namespace GSD.B18.DiagonalOverlap
open scoped BigOperators
-- c is the square root of the equal mass of one diagonal cell.
theorem single_cell_bound (p q c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    min (c^2) (p*q) ≤ c*((p+q)/2) := by
  rcases le_total c ((p+q)/2) with h|h
  · apply (min_le_left _ _).trans
    nlinarith [mul_nonneg hc (sub_nonneg.mpr h)]
  · apply (min_le_right _ _).trans
    nlinarith [sq_nonneg (p-q), mul_nonneg (show 0 ≤ (p+q)/2 by positivity) (sub_nonneg.mpr h)]

theorem independent_overlap_le {α : Type} [Fintype α] (p q : α → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    (∑ i, min (c^2) (p i*q i)) ≤ c := by
  calc
    _ ≤ ∑ i, c*((p i+q i)/2) := Finset.sum_le_sum (fun i _ => single_cell_bound _ _ _ (hp i) (hq i) hc)
    _ = c := by rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, sp, sq]; ring

-- Attaining distribution: probability c on each member of the selected support.
theorem capped_uniform_attains {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (c : ℝ) (h : (s.card : ℝ) * c = 1) :
    (∑ i : α, if i ∈ s then c else 0) = 1 ∧
    (∑ i : α, min (c^2) ((if i ∈ s then c else 0)^2)) = c := by
  classical
  constructor
  · simpa [Finset.sum_ite_mem, nsmul_eq_mul] using h
  · calc
      _ = ∑ i : α, if i ∈ s then c^2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ s <;> simp [hi, sq_nonneg]
      _ = (s.card : ℝ)*c^2 := by simp [Finset.sum_ite_mem, nsmul_eq_mul]
      _ = c := by rw [pow_two, ← mul_assoc,h,one_mul]

-- C100's two-coordinate mass transfer, before either cap is crossed.
theorem concentrate (a b δ : ℝ) (hab : a ≤ b) (hd : 0 ≤ δ) :
    a^2 + b^2 ≤ (a-δ)^2 + (b+δ)^2 := by
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hab),sq_nonneg δ]
-- Exact optimum (not just an upper bound) for every positive square alphabet size.
theorem square_optimum {α : Type} [Fintype α] (k : ℕ) (hk : 0 < k)
    (hcard : Fintype.card α = k^2) :
    IsGreatest {v : ℝ | ∃ p q : α → ℝ,
       (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
       (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
       v = ∑ i, min (1 / (Fintype.card α : ℝ)) (p i*q i)} (1/(k:ℝ)) := by
  classical
  have hm : 1 / (Fintype.card α : ℝ) = (1 / (k:ℝ))^2 := by
    rw [hcard, Nat.cast_pow, div_pow, one_pow]
  have hn : k ≤ (Finset.univ : Finset α).card := by
    rw [Finset.card_univ, hcard, pow_two]
    simpa using Nat.mul_le_mul_left k hk
  obtain ⟨s, _, hs⟩ := Finset.le_card_iff_exists_subset_card.mp hn
  have hnorm : (s.card:ℝ)*(1/(k:ℝ))=1 := by rw [hs]; field_simp
  have hc := capped_uniform_attains s _ hnorm
  let p : α → ℝ := fun i => if i ∈ s then 1/(k:ℝ) else 0
  have hp : ∀ i, 0 ≤ p i := by intro i; dsimp [p]; split_ifs <;> positivity
  constructor
  · refine ⟨p,p,hp,hp,hc.1,hc.1,?_⟩
    simpa only [hm,← sq,p] using hc.2.symm
  · rintro v ⟨f,g,hf,hg,sf,sg,rfl⟩
    simp only [hm]
    exact independent_overlap_le f g _ (by positivity) hf hg sf sg

end GSD.B18.DiagonalOverlap
