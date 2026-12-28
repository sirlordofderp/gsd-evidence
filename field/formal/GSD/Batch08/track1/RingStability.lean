import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace GSD8.DistanceRepair

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

noncomputable def repair (u : I → ℝ) (d : I → I → ℝ) (j : I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => u i + d i j)

theorem repair_box (u : I → ℝ) (d : I → I → ℝ) (slack : ℝ)
    (hzero : ∀ j, d j j = 0) (hgap : ∀ i j, u j - u i ≤ d i j + slack) (j : I) :
    u j - slack ≤ repair u d j ∧ repair u d j ≤ u j := by
  constructor
  · apply Finset.le_inf'
    intro i _
    linarith [hgap i j]
  · simpa only [repair, hzero, add_zero] using (Finset.inf'_le (s := (Finset.univ : Finset I))
       (fun i => u i + d i j) (Finset.mem_univ j))

theorem repair_feasible (u : I → ℝ) (d : I → I → ℝ)
    (htri : ∀ i j k, d i k ≤ d i j + d j k) (j k : I) :
    repair u d k - repair u d j ≤ d j k := by
  suffices h : repair u d k - d j k ≤ repair u d j by linarith
  apply Finset.le_inf'
  intro i hi
  have v : repair u d k ≤ u i + d i k :=
    Finset.inf'_le (s := (Finset.univ : Finset I)) (fun a => u a + d a k) hi
  linarith [htri i j k]

theorem edge_deviation (u : I → ℝ) (d : I → I → ℝ) (slack : ℝ)
    (hzero : ∀ j, d j j = 0) (hgap : ∀ i j, u j - u i ≤ d i j + slack) (j k : I) :
    |(repair u d k - repair u d j) - (u k - u j)| ≤ slack := by
  obtain ⟨hl,hu⟩ := repair_box u d slack hzero hgap j
  obtain ⟨gl,gu⟩ := repair_box u d slack hzero hgap k
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end GSD8.DistanceRepair
