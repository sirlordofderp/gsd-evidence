import Mathlib.LinearAlgebra.Span

/- Ω100 C51/G1: the observable space for fixed deterministic operations.
   The linear forms below represent expectations when supplied by a law. -/
namespace GSD.B24.FutureObservables

variable {R X G J : Type*} [Field R]

def pull (F : G → X → X) (g : G) : (X → R) →ₗ[R] (X → R) where
  toFun h := fun x => h (F g x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def future (F : G → X → X) : List G → (X → R) → (X → R)
  | [], h => h
  | g :: w, h => pull F g (future F w h)

def generators (F : G → X → X) (task : J → X → R) : Set (X → R) :=
  {v | v = 1 ∨ ∃ w j, v = future F w (task j)}

def observable (F : G → X → X) (task : J → X → R) : Submodule R (X → R) :=
  Submodule.span R (generators F task)

theorem one_mem (F : G → X → X) (task : J → X → R) :
    (1 : X → R) ∈ observable F task :=
  Submodule.subset_span (Or.inl rfl : (1 : X → R) ∈ generators F task)

theorem future_mem (F : G → X → X) (task : J → X → R) (w : List G) (j : J) :
    future F w (task j) ∈ observable F task :=
  Submodule.subset_span (Or.inr ⟨w, j, rfl⟩ : future F w (task j) ∈ generators F task)

theorem pull_closed (F : G → X → X) (task : J → X → R) (g : G)
    {h : X → R} (hh : h ∈ observable F task) : pull F g h ∈ observable F task := by
  have incl : observable F task ≤ (observable F task).comap (pull F g) := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases hv with h1 | ⟨w, j, hword⟩
    · subst v
      exact one_mem F task
    · subst v
      exact future_mem F task (g :: w) j
  exact incl hh

theorem least_closed (F : G → X → X) (task : J → X → R)
    (U : Submodule R (X → R)) (h1 : (1 : X → R) ∈ U)
    (ht : ∀ j, task j ∈ U) (hc : ∀ g, ∀ v ∈ U, pull F g v ∈ U) :
    observable F task ≤ U := by
  apply Submodule.span_le.mpr
  intro v hv
  rcases hv with h | ⟨w, j, h⟩
  · simpa only [h] using h1
  · subst v
    induction w with
    | nil => exact ht j
    | cons g w ih => exact hc g _ ih

/-- Laws are normalized, so their linear expectations already agree on the constant one. -/
theorem normalized_agree_iff (F : G → X → X) (task : J → X → R)
    (L M : (X → R) →ₗ[R] R) (hn : L 1 = M 1) :
    (∀ w j, L (future F w (task j)) = M (future F w (task j))) ↔
    ∀ v ∈ observable F task, L v = M v := by
  constructor
  · intro h
    have incl : observable F task ≤ LinearMap.eqLocus L M := by
      apply Submodule.span_le.mpr
      intro v hv
      rcases hv with h1 | ⟨w, j, hw⟩
      · subst v; exact hn
      · subst v; exact h w j
    exact fun _ hv => incl hv
  · intro h w j
    exact h _ (future_mem F task w j)

end GSD.B24.FutureObservables
