import Mathlib.Tactic
import Mathlib.Data.Fintype.Option

namespace GSD32.SingleSwap

abbrev X := Option Bool
abbrev low : X := some false
abbrev mid : X := none
abbrev high : X := some true

def value : X → ℝ
  | some false => 0
  | none => 1
  | some true => 2

def fits (x : X) (r : ℝ) : Prop := |r - value x| ≤ 1/2

def shares (x y : X) : Prop := ∃ r, fits x r ∧ fits y r

def swap (x : X) : X := x.map Bool.not

noncomputable def answer (b : Bool) : ℝ := if b then 3/2 else 1/2

def cell (b : Bool) (x : X) : Prop := x = mid ∨ x = some b

def initial (x : X) : Bool := x.getD false

theorem opposite_not_shared : ¬ shares low high := by
  rintro ⟨r, h, k⟩
  have h' := (abs_le.mp h).2
  have k' := (abs_le.mp k).1
  change r - 0 ≤ 1/2 at h'
  change -(1/2 : ℝ) ≤ r - 2 at k'
  linarith

theorem sharing_not_transitive :
    shares low mid ∧ shares mid high ∧ ¬ shares low high := by
  refine ⟨⟨1/2, ?_, ?_⟩, ⟨3/2, ?_, ?_⟩, opposite_not_shared⟩ <;>
    norm_num [fits, value, abs_of_neg, abs_of_nonneg]

/-- Statics: any admissible deterministic decoder separates the two outer starts. -/
theorem two_labels_necessary {L : Type*} [Fintype L] (enc : X → L) (out : L → ℝ)
    (ok : ∀ x, fits x (out (enc x))) : 2 ≤ Fintype.card L := by
  have ne : enc low ≠ enc high := fun h =>
    opposite_not_shared ⟨out (enc low), ok low, h ▸ ok high⟩
  have inj : Function.Injective (fun b : Bool => enc (some b)) := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl
  simpa using Fintype.card_le_of_injective _ inj

/-- Each cell admits its listed answer, and one swap sends it into the other cell. -/
theorem cover_swap (b : Bool) (x : X) :
    cell b x → fits x (answer b) ∧ cell (!b) (swap x) := by
  intro h
  rcases h with rfl | rfl <;>
    cases b <;> norm_num [cell, fits, value, answer, swap, abs_of_neg, abs_of_nonneg]

/-- The fixed middle point begins in the lower cell and reaches the upper label after one
step. The cell invariant proves correctness at every repetition, including none. -/
theorem two_labels_online :
    (∀ x (n : ℕ), fits ((swap^[n]) x) (answer ((Bool.not^[n]) (initial x)))) ∧
    swap mid = mid ∧ initial mid = false ∧ Bool.not (initial mid) = true := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro x n
  have inv (k : ℕ) : cell ((Bool.not^[k]) (initial x)) ((swap^[k]) x) := by
    induction k with
    | zero =>
      cases x with
      | none => exact Or.inl rfl
      | some b => exact Or.inr rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (cover_swap _ _ ih).2
  exact (cover_swap _ _ (inv n)).1

/-- A canonical encoder must use the same label on a state whenever it is revisited.
Commuting with the swap forces any middle/outer identification to identify both outers. -/
theorem canonical_injective {L : Type*} (enc : X → L) (step : L → L) (out : L → ℝ)
    (ok : ∀ x, fits x (out (enc x))) (comm : ∀ x, enc (swap x) = step (enc x)) :
    Function.Injective enc := by
  have ne : enc low ≠ enc high := by
    intro h
    have b := ok high
    rw [←h] at b
    exact opposite_not_shared ⟨out (enc low), ok low, b⟩
  have transport {x y} (h : enc x = enc y) : enc (swap x) = enc (swap y) :=
    (comm x).trans ((congrArg step h).trans (comm y).symm)
  have mlo : enc mid ≠ enc low := by
    intro h
    have t : enc mid = enc high := transport h
    exact ne (h.symm.trans t)
  have mhi : enc mid ≠ enc high := by
    intro h
    have t : enc mid = enc low := transport h
    exact ne (t.symm.trans h)
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      cases b
      · exact (mlo h).elim
      · exact (mhi h).elim
  | some a =>
    cases y with
    | none =>
      cases a
      · exact (mlo h.symm).elim
      · exact (mhi h.symm).elim
    | some b =>
      cases a <;> cases b
      · rfl
      · exact (ne h).elim
      · exact (ne h.symm).elim
      · rfl

theorem three_canonical_labels_necessary {L : Type*} [Fintype L]
    (enc : X → L) (step : L → L) (out : L → ℝ)
    (ok : ∀ x, fits x (out (enc x))) (comm : ∀ x, enc (swap x) = step (enc x)) :
    3 ≤ Fintype.card L := by
  simpa using Fintype.card_le_of_injective _ (canonical_injective enc step out ok comm)

theorem three_canonical_labels_attain :
    Fintype.card X = 3 ∧ (∀ x, id (swap x) = swap (id x)) ∧
    (∀ x (n : ℕ), fits ((swap^[n]) x) (value ((swap^[n]) (id x)))) := by
  refine ⟨by simp, fun _ => rfl, ?_⟩
  intro x n
  norm_num [fits]

end GSD32.SingleSwap
