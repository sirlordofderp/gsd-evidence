import Mathlib.Tactic
namespace Thoth9.AdjacentObservations
def exch (k n : Nat) : Nat := if n = k then k+1 else if n = k+1 then k else n

theorem involution (k x : Nat) : exch k (exch k x) = x := by
  unfold exch; split_ifs <;> omega

theorem other_comparisons (k x y : Nat) (h : ¬(x=k ∧ y=k+1)) (h' : ¬(x=k+1 ∧ y=k)) :
    (exch k x < exch k y) ↔ (x < y) := by
  unfold exch; split_ifs <;> omega

theorem target_flips (k : Nat) : k < k+1 ∧ ¬(exch k k < exch k (k+1)) := by
  unfold exch; split_ifs <;> omega

def Licensed (k : Nat) := {p : Nat × Nat // ¬(p.1=k ∧ p.2=k+1) ∧ ¬(p.1=k+1 ∧ p.2=k)}

theorem observations_identical (k : Nat) :
    (fun p : Licensed k => decide (p.val.1 < p.val.2)) =
      (fun p : Licensed k => decide (exch k p.val.1 < exch k p.val.2)) := by
  funext p
  have h := other_comparisons k _ _ p.property.1 p.property.2
  by_cases hp : p.val.1 < p.val.2
  · simp [hp, h.mpr hp]
  · have hn := mt h.mp hp; simp [hp, hn]

theorem no_exact_decoder (k : Nat) (decoder : (Licensed k → Bool) → Bool) :
    ¬(decoder (fun p => decide (p.val.1 < p.val.2)) = true ∧
      decoder (fun p => decide (exch k p.val.1 < exch k p.val.2)) = false) := by
  rw [observations_identical]; intro h; have := h.1.symm.trans h.2; cases this
end Thoth9.AdjacentObservations
