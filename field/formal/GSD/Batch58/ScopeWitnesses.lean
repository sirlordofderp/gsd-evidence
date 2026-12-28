import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Review.Witness
open Real
-- If the family includes all five coordinates, decoding all their
-- patterns takes at least 32 rows, even if every pair is present too.
theorem five {N : ℕ} (a : Fin N → Fin 5 → Bool)
    (full : Function.Surjective a) : 32 ≤ N := by
  have h := Fintype.card_le_of_surjective a full
  simpa [Fintype.card_fun] using h

-- With b=2,k=5 the claimed upper expression is (log 40+1)/(-log(3/4)).
-- A deliberately loose bound suffices to separate its ceiling from 32.
theorem pair_bound : (log 40 + 1) / (-log (3/4)) ≤ 28 := by
  have lo : log (3/4) ≤ -1/4 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)]
  have up : log 40 ≤ 6 := by
    have a := log_le_log (by norm_num : (0:ℝ)<40) (by norm_num : (40:ℝ) ≤ 2^6)
    rw [log_pow] at a
    norm_num at a
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_le_iff (by linarith)]
  linarith

-- Unbounded strip prior. The record is x, the target is y, |y| ≤ 1.
theorem strip :
    (∀ r : ℝ, ∃ x y : ℝ, |y| ≤ 1 ∧ r < |x|) ∧
    (∀ x y : ℝ, |y| ≤ 1 → |y - (fun _ : ℝ => (0:ℝ)) x| ≤ 1) ∧
    (∀ d : ℝ → ℝ, ∃ x y : ℝ, |y| ≤ 1 ∧ 1 ≤ |y - d x|) := by
  refine ⟨fun r => ⟨r+1,0,by norm_num,by linarith [le_abs_self (r+1)]⟩,
    fun x y h => by simpa, ?_⟩
  intro d
  by_cases h : 0 ≤ d 0
  · exact ⟨0,-1,by norm_num,by linarith [neg_le_abs (-1-d 0)]⟩
  exact ⟨0,1,by norm_num,by linarith [le_abs_self (1-d 0)]⟩

-- A crossing time with a strict upper target is an infimum only.
theorem no_first {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : StrictMono f) :
    (∃ s, 0 ≤ s ∧ f t < f s) ∧
    ∀ s, 0 ≤ s → f t < f s → ∃ u, 0 ≤ u ∧ u < s ∧ f t < f u := by
  refine ⟨⟨t+1, by linarith,h (by linarith)⟩,?_⟩
  intro s _ hs
  have a := h.lt_iff_lt.mp hs
  exact ⟨(t+s)/2,by linarith,by linarith,h (by linarith)⟩

-- A port permutation preserving a separating seed and commuting with
-- all named moves fixes every point.
theorem free {G X C : Type} [Group G] [MulAction G X]
    (c : X → C) (sep : ∀ x y, (∀ g : G, c (g • x) = c (g • y)) → x = y)
    (p : Equiv.Perm X) (eqv : ∀ (g : G) x, p (g • x) = g • p x)
    (pres : ∀ x, c (p x) = c x) : p = 1 := by
  ext x
  apply sep
  intro g
  rw [← eqv, pres]
  rfl

#print axioms five
#print axioms pair_bound
#print axioms strip
#print axioms no_first
#print axioms free
end Review.Witness
