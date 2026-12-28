import Mathlib.Data.Real.EReal
import Mathlib.Tactic.NormNum

/-! The cost image is taken only after fixing the carrier of implementations,
the feasibility set, and the valuation. A scalar floor is an infimum,
not a promise that any implementation attains that value. -/
namespace GSD37.AttainableCosts

open Set
variable {I C : Type*}

def attainable (cost : I → C) (feasible : Set I) : Set C :=
  cost '' feasible

noncomputable def floor [CompleteLattice C] (cost : I → C) (feasible : Set I) : C :=
  sInf (attainable cost feasible)

theorem attainable_mono (cost : I → C) {s t : Set I} (h : s ⊆ t) :
    attainable cost s ⊆ attainable cost t :=
  fun _ ⟨i, hi, eq⟩ => ⟨i, h hi, eq⟩

theorem floor_antitone [CompleteLattice C] (cost : I → C) :
    Antitone (floor cost) :=
  fun _ _ h => sInf_le_sInf (attainable_mono cost h)

theorem empty_cost (cost : I → EReal) :
    floor cost ∅ = (⊤ : EReal) := by
  simp [floor, attainable]

def openCosts : Set EReal :=
  Ioo ((0 : ℝ) : EReal) ((1 : ℝ) : EReal)

theorem nonattainment :
    openCosts.Nonempty ∧ floor id openCosts = ((0 : ℝ) : EReal) ∧
      floor id openCosts ∉ openCosts := by
  have lt : ((0 : ℝ) : EReal) < ((1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr zero_lt_one
  have lower : floor id openCosts = ((0 : ℝ) : EReal) := by
    simpa only [floor, attainable, image_id, openCosts] using csInf_Ioo lt
  exact ⟨nonempty_Ioo.mpr lt, lower, by rw [lower]; exact fun h => (lt_irrefl _) h.1⟩

def tradeoff : Set (EReal × EReal) :=
  {((↑(1 : ℝ) : EReal), (↑(2 : ℝ) : EReal)), ((↑(2 : ℝ) : EReal), (↑(1 : ℝ) : EReal))}

theorem two_costs_no_common_minimizer :
    floor Prod.fst tradeoff = ((1 : ℝ) : EReal) ∧
    floor Prod.snd tradeoff = ((1 : ℝ) : EReal) ∧
    ¬ ∃ p ∈ tradeoff, p.1 = floor Prod.fst tradeoff ∧ p.2 = floor Prod.snd tradeoff := by
  have lt : ((1 : ℝ) : EReal) < ((2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by norm_num)
  have f₁ : floor Prod.fst tradeoff = ((1 : ℝ) : EReal) := by
    simp only [floor, attainable, tradeoff, image_insert_eq, image_singleton, sInf_insert,
      sInf_singleton, inf_eq_left.mpr lt.le]
  have f₂ : floor Prod.snd tradeoff = ((1 : ℝ) : EReal) := by
    simp only [floor, attainable, tradeoff, image_insert_eq, image_singleton, sInf_insert,
      sInf_singleton, inf_eq_right.mpr lt.le]
  refine ⟨f₁, f₂, ?_⟩
  rintro ⟨p, hp, h₁, h₂⟩
  rw [f₁] at h₁; rw [f₂] at h₂
  simp only [tradeoff, mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact lt.ne h₂.symm
  · exact lt.ne h₁.symm

end GSD37.AttainableCosts
