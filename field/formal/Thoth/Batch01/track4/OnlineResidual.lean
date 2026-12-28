import Lean
/- CSC-001 C038 Division 4, FOUNDATIONS.md §1, deterministic online model.
The state argument is the *complete* future-relevant state. No resource
or implementation claim follows if an unmodeled store is used. -/
namespace Thoth.C038
variable {A S O : Type}

def run (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: w => run step (step s a) w

theorem run_append (step : S → A → S) (s : S) (u v : List A) :
    run step s (u ++ v) = run step (run step s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a _u ih => exact ih _

def residual (f : List A → O) (u : List A) : List A → O :=
  fun v => f (u ++ v)

def future (step : S → A → S) (out : S → O) (s : S) : List A → O :=
  fun v => out (run step s v)

theorem future_is_residual (step : S → A → S) (out : S → O) (s0 : S)
    (f : List A → O) (correct : ∀ w, out (run step s0 w) = f w) (u : List A) :
    future step out (run step s0 u) = residual f u := by
  funext z
  exact (congrArg out (run_append step s0 u z)).symm.trans (correct _)

theorem merged_histories_agree (step : S → A → S) (out : S → O) (s0 : S)
    (f : List A → O) (correct : ∀ w, out (run step s0 w) = f w)
    {u v : List A} (h : run step s0 u = run step s0 v) :
    residual f u = residual f v :=
  (future_is_residual step out s0 f correct u).symm.trans
    ((congrArg (future step out) h).trans (future_is_residual step out s0 f correct v))

/-- Image of reachable physical states under future is exactly the set of
residuals; this makes surjectivity explicit without choosing representatives. -/
theorem reachable_image (step : S → A → S) (out : S → O) (s0 : S)
    (f : List A → O) (correct : ∀ w, out (run step s0 w) = f w) (q : List A → O) :
    (∃ s, (∃ u, run step s0 u = s) ∧ future step out s = q) ↔
    ∃ u, residual f u = q := by
  constructor
  · rintro ⟨s,⟨u,rfl⟩,hq⟩
    exact ⟨u,(future_is_residual _ _ _ _ correct u).symm.trans hq⟩
  · rintro ⟨u,hq⟩
    exact ⟨_,⟨u,rfl⟩,(future_is_residual _ _ _ _ correct u).trans hq⟩

/-- The actual map preserves stopping readout and consumes one next letter in
the residual machine by left derivation. -/
theorem future_laws (step : S → A → S) (out : S → O) :
    (∀ s, future step out s [] = out s) ∧
    (∀ s a z, future step out (step s a) z = future step out s (a :: z)) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- These two laws uniquely determine the future map (on all configurations,
including unreachable ones if the laws are also imposed there). -/
theorem unique_future (step : S → A → S) (out : S → O) (φ : S → List A → O)
    (stop : ∀ s, φ s [] = out s)
    (next : ∀ s a z, φ s (a::z) = φ (step s a) z) :
    φ = future step out := by
  funext s z
  induction z generalizing s with
  | nil => exact stop s
  | cons a z ih => exact (next s a z).trans (ih _)

#print axioms Thoth.C038.run_append
#print axioms Thoth.C038.future_is_residual
#print axioms Thoth.C038.merged_histories_agree
#print axioms Thoth.C038.reachable_image
#print axioms Thoth.C038.future_laws
#print axioms Thoth.C038.unique_future
end Thoth.C038
