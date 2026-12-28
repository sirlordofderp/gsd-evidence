import Mathlib.Logic.Basic
namespace CSC16.JointFailure

theorem certificate_iff_hits {Q V : Type} (allowed pass : (Q → V) → Prop)
    (actual : Q → V) (read : Q → Prop) :
    (∀ t, allowed t → (∀ q, read q → actual q = t q) → pass t) ↔
    (∀ t, allowed t → ¬ pass t → ∃ q, read q ∧ actual q ≠ t q) := by
  classical
  constructor
  · intro h t ha bad
    by_contra hn
    apply bad
    apply h t ha
    intro q hq
    by_contra ne
    exact hn ⟨q, hq, ne⟩
  · intro h t ha agree
    by_contra bad
    obtain ⟨q, hq, ne⟩ := h t ha bad
    exact ne (agree q hq)

theorem joint_not_single :
    let pass := fun t : Bool → Bool => ¬ (t false = true ∧ t true = true)
    pass (fun _ => false) ∧ pass (fun q => q) ∧
    pass (fun q => !q) ∧ ¬ pass (fun _ => true) := by decide

theorem one_observed_false_suffices (t : Bool → Bool) (q : Bool) (h : t q = false) :
    ¬ (t false = true ∧ t true = true) := by
  intro both
  cases q with
  | false => simp [h] at both
  | true => simp [h] at both

end CSC16.JointFailure
