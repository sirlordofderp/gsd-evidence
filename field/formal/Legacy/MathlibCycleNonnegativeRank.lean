import MathlibStochasticFactorization
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace UCFH.Wave77

open UCFH.Wave76

universe u v
variable {X : Type u} {L : Type v} [Fintype X] [Fintype L]

theorem diagonal_fooling_lower (M : X → X → ℚ) (E : X → L → ℚ) (D : L → X → ℚ)
    (hE : ∀ x l, 0 ≤ E x l) (hD : ∀ l x, 0 ≤ D l x)
    (fac : ∀ x y, M x y = channelProduct E D x y)
    (diag : ∀ x, 0 < M x x)
    (cross : ∀ x y, x ≠ y → M x y = 0 ∨ M y x = 0) :
    Fintype.card X ≤ Fintype.card L := by
  classical
  have hex (x : X) : ∃ l, 0 < E x l * D l x := by
    by_contra! h
    have hh : (∑ l : L, E x l * D l x) ≤ 0 := Finset.sum_nonpos (fun l _ => h l)
    have hd := diag x
    rw [fac x x] at hd
    exact (not_lt_of_ge hh) hd
  choose encode positive using hex
  have nonzeroL (x : X) : E x (encode x) ≠ 0 := by
    intro h
    have hp := positive x
    rw [h, zero_mul] at hp
    exact (lt_irrefl (0 : ℚ)) hp
  have nonzeroR (x : X) : D (encode x) x ≠ 0 := by
    intro h
    have hp := positive x
    rw [h, mul_zero] at hp
    exact (lt_irrefl (0 : ℚ)) hp
  have term_zero (x y : X) (l : L) (hz : M x y = 0) : E x l * D l y = 0 := by
    have hm : E x l * D l y ≤ ∑ j : L, E x j * D j y :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hE x j) (hD j y)) (Finset.mem_univ l)
    change E x l * D l y ≤ channelProduct E D x y at hm
    rw [← fac x y, hz] at hm
    exact le_antisymm hm (mul_nonneg (hE x l) (hD l y))
  apply Fintype.card_le_of_injective encode
  intro x y eq
  by_contra ne
  rcases cross x y ne with hxy | hyx
  · have hn : D (encode x) y ≠ 0 := by rw [eq]; exact nonzeroR y
    exact (mul_ne_zero (nonzeroL x) hn) (term_zero x y (encode x) hxy)
  · have hn : D (encode y) x ≠ 0 := by rw [← eq]; exact nonzeroR x
    exact (mul_ne_zero (nonzeroL y) hn) (term_zero y x (encode y) hyx)

def cycleChannel (i j : Fin 4) : ℚ :=
  if j = i ∨ j = i + 1 then 1/2 else 0

theorem cycle_support_cross (i j : Fin 4) (h : i ≠ j) :
    cycleChannel i j = 0 ∨ cycleChannel j i = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; exact h rfl) | (left; rfl) | (right; rfl)

theorem cycle_latent_lower (E : Fin 4 → L → ℚ) (D : L → Fin 4 → ℚ)
    (hE : ∀ x l, 0 ≤ E x l) (hD : ∀ l y, 0 ≤ D l y)
    (fac : ∀ x y, cycleChannel x y = channelProduct E D x y) :
    4 ≤ Fintype.card L := by
  have hd (x : Fin 4) : 0 < cycleChannel x x := by norm_num [cycleChannel]
  simpa using diagonal_fooling_lower cycleChannel E D hE hD fac hd cycle_support_cross

def directEncoder (i j : Fin 4) : ℚ := if i = j then 1 else 0

theorem cycle_upper : RowStochastic directEncoder ∧ RowStochastic cycleChannel ∧
    ∀ x y, cycleChannel x y = channelProduct directEncoder cycleChannel x y := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    unfold directEncoder
    split <;> norm_num
  · intro i
    rw [Finset.sum_eq_single i]
    · simp [directEncoder]
    · intro j _ hj
      simp [directEncoder, Ne.symm hj]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · intro i j
    unfold cycleChannel
    split <;> norm_num
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, cycleChannel, Fin.ext_iff, Fin.val_add]
  · intro i j
    unfold channelProduct
    rw [Finset.sum_eq_single i]
    · simp [directEncoder]
    · intro l _ hl
      simp [directEncoder, Ne.symm hl]
    · intro h
      exact (h (Finset.mem_univ i)).elim

#print axioms diagonal_fooling_lower
#print axioms cycle_latent_lower
#print axioms cycle_upper

end UCFH.Wave77
