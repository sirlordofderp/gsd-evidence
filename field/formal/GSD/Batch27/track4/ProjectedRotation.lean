import Mathlib.Topology.MetricSpace.PseudoMetric

/-! C67/G1, line 2, final error estimate only. The exact and projected
trajectories start together. The projection-error assumption need hold
only along the projected trajectory, not on the whole ambient space. -/
namespace GSD.B27.ProjectedRotation

variable {X : Type*} [PseudoMetricSpace X]

theorem projected_step (F : X → X) (x y y' : X) (ε : ℝ)
    (nonexp : ∀ a b, dist (F a) (F b) ≤ dist a b)
    (localError : dist (F y) y' ≤ ε) :
    dist (F x) y' ≤ dist x y + ε :=
  (dist_triangle _ (F y) _).trans (add_le_add (nonexp x y) localError)

theorem cumulative_error (F : ℕ → X → X) (exactPath projectedPath : ℕ → X) (ε : ℝ)
    (init : exactPath 0 = projectedPath 0)
    (exactStep : ∀ t, exactPath (t+1) = F t (exactPath t))
    (nonexp : ∀ t a b, dist (F t a) (F t b) ≤ dist a b)
    (localError : ∀ t, dist (F t (projectedPath t)) (projectedPath (t+1)) ≤ ε)
    (h : ℕ) : dist (exactPath h) (projectedPath h) ≤ (h : ℝ) * ε := by
  induction h with
  | zero => simp [init]
  | succ h ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exactStep h]
    exact (projected_step _ _ _ _ ε (nonexp h) (localError h)).trans
      (add_le_add_right ih ε)

end GSD.B27.ProjectedRotation
