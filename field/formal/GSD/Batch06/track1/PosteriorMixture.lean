import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/- T021: local positive posterior compatibility on one independently parameterized
action branch. A kernel witness specifies its joint probabilities by Bayes. -/
namespace GSD6.Posterior
open BigOperators
variable {I Y : Type} [Fintype I] [Fintype Y]

def Mix (p : I → ℝ) (R : I → Y → ℝ) (m : Y → ℝ) : Prop :=
  (∀ y, 0 < m y) ∧ ∀ i, ∑ y, m y * R i y = p i

def MarkedBranch (p : I → ℝ) (R : I → Y → ℝ) (m : Y → ℝ) : Prop :=
  (∀ y, 0 < m y) ∧ ∑ y, m y = 1 ∧ ∃ K : I → Y → ℝ,
    (∀ i y, 0 < K i y) ∧ (∀ i, ∑ y, K i y = 1) ∧
    ∀ i y, p i * K i y = m y * R i y

theorem branch_iff_mix (p : I → ℝ) (R : I → Y → ℝ) (m : Y → ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hR : ∀ i y, 0 < R i y) (hcol : ∀ y, ∑ i, R i y = 1) :
    MarkedBranch p R m ↔ Mix p R m := by
  constructor
  · rintro ⟨hm,_,K,_,hr,hb⟩
    refine ⟨hm,fun i => ?_⟩
    simp_rw [← hb i]; rw [← Finset.mul_sum, hr, mul_one]
  · rintro ⟨hm,hrow⟩
    have mass : ∑ y, m y = 1 := calc
      ∑ y, m y = ∑ y, m y * (∑ i, R i y) := by simp_rw [hcol, mul_one]
      _ = ∑ y, ∑ i, m y * R i y := by simp_rw [Finset.mul_sum]
      _ = ∑ i, ∑ y, m y * R i y := Finset.sum_comm
      _ = 1 := by simp_rw [hrow]; exact hn
    refine ⟨hm,mass,fun i y => m y * R i y / p i,fun i y => div_pos (mul_pos (hm y) (hR i y)) (hp i),?_,?_⟩
    · intro i; rw [← Finset.sum_div, hrow, div_self (ne_of_gt (hp i))]
    · intro i y; field_simp [ne_of_gt (hp i)]

theorem binary_nonidentification (t : ℝ) (h : 0 < t) (ht : t < 1/2) :
    let p : Bool → ℝ := fun _ => 1/2
    let R : Bool → Fin 3 → ℝ := fun i y =>
      if i then (![1/4,1/2,3/4] : Fin 3 → ℝ) y else (![3/4,1/2,1/4] : Fin 3 → ℝ) y
    Mix p R (![t,1-2*t,t] : Fin 3 → ℝ) := by
  dsimp only
  constructor
  · intro y; fin_cases y <;> simp <;> linarith
  · intro i; cases i <;> simp [Fin.sum_univ_succ] <;> ring
#print axioms branch_iff_mix
#print axioms binary_nonidentification
end GSD6.Posterior
