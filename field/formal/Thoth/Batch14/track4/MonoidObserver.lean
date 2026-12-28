import Lean

namespace CSC14.MonoidObserver

def run {S A : Type} (step : S → A → S) (s : S) (w : List A) := w.foldl step s

theorem run_append {S A : Type} (step : S → A → S) (s : S) (u v : List A) :
    run step s (u ++ v) = run step (run step s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a _ ih => exact ih (step s a)

-- Check pairs (start,q) for q reachable and accepting. Reject if they
-- have a common suffix accepted from start but not from q.
theorem submonoid_test {S A : Type} (step : S → A → S) (start : S) (acc : S → Prop) :
   (acc (run step start []) ∧
    ∀ u v, acc (run step start u) → acc (run step start v) → acc (run step start (u++v))) ↔
   (acc start ∧ ∀ q, (∃ u, run step start u = q) → acc q →
      ∀ v, acc (run step start v) → acc (run step q v)) := by
  constructor
  · rintro ⟨h,closed⟩
    refine ⟨h,?_⟩
    rintro q ⟨u,rfl⟩ hu v hv
    rw [← run_append]
    exact closed u v hu hv
  · rintro ⟨h,valid⟩
    refine ⟨h,?_⟩
    intro u v hu hv
    rw [run_append]
    exact valid _ ⟨u,rfl⟩ hu _ hv

end CSC14.MonoidObserver
