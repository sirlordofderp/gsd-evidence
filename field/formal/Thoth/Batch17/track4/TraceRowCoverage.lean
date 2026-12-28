import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

namespace CSC17.TraceRowCoverage
variable {A O : Type*}

/-- Full trace at a licensed word supplies final observations at every prefix. -/
def EqualTrace (f g : List A → O) (w : List A) : Prop :=
  ∀ u v : List A, w = u ++ v → f u = g u

theorem pad_to_depth (a : A) (u : List A) (d : Nat) (hu : u.length ≤ d) :
    ∃ v : List A, (u ++ v).length = d := by
  refine ⟨List.replicate (d - u.length) a, ?_⟩
  simp only [List.length_append, List.length_replicate]
  omega

theorem exact_depth_covers_row (a : A) (p : List A) (f g : List A → O) (d : Nat)
    (observed : ∀ w : List A, w.length = d → EqualTrace f g (p ++ w)) :
    ∀ u : List A, u.length ≤ d → f (p ++ u) = g (p ++ u) := by
  intro u hu
  obtain ⟨v,hv⟩ := pad_to_depth a u d hu
  exact observed (u ++ v) hv (p ++ u) v (List.append_assoc _ _ _).symm

/-- The number of indexed requests with R rows and all d-position suffixes.
Indices can denote repeated physical words: this is a no-dedup charge. -/
theorem row_request_count [Fintype A] (R d : Nat) :
    Fintype.card (Fin R × (Fin d → A)) = R * Fintype.card A ^ d := by simp

end CSC17.TraceRowCoverage
