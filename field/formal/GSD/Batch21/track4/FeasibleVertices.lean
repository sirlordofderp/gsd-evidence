import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/- C66/G1. Static exact positive-mixture charts of ALL points in a real
polytope. "Feasible" means each representative belongs to that same polytope.
No event dynamics or program cost is represented by this module. -/
namespace GSD.B21.FeasibleVertices

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Serves (P R : Set E) : Prop := R ⊆ P ∧ P ⊆ convexHull ℝ R

theorem serves_iff_hull_eq {P R : Set E} (hP : Convex ℝ P) :
    Serves P R ↔ convexHull ℝ R = P := by
  constructor
  · intro h
    exact (convexHull_min h.1 hP).antisymm h.2
  · intro h
    rw [← h]
    exact ⟨subset_convexHull ℝ _, Subset.rfl⟩

theorem vertices_required {P R : Set E} (hP : Convex ℝ P) (h : Serves P R) :
    P.extremePoints ℝ ⊆ R := by
  rw [← (serves_iff_hull_eq hP).mp h]
  exact extremePoints_convexHull_subset

theorem vertices_attain {S : Set E} (hS : S.Finite) :
    Serves (convexHull ℝ S) ((convexHull ℝ S).extremePoints ℝ) := by
  have hf : ((convexHull ℝ S).extremePoints ℝ).Finite :=
    hS.subset extremePoints_convexHull_subset
  apply (serves_iff_hull_eq (convex_convexHull ℝ _)).mpr
  have hk := closure_convexHull_extremePoints hS.isCompact_convexHull (convex_convexHull ℝ S)
  rwa [hf.isCompact_convexHull.isClosed.closure_eq] at hk

/-- Finite, exact, feasible chart: the vertex dictionary serves every point,
and is contained in every feasible dictionary that does. -/
theorem least_chart {S : Set E} (hS : S.Finite) :
    ∃ V : Finset E, (↑V : Set E) = (convexHull ℝ S).extremePoints ℝ ∧
      Serves (convexHull ℝ S) (↑V : Set E) ∧
      ∀ R : Finset E, Serves (convexHull ℝ S) (↑R : Set E) → V.card ≤ R.card := by
  classical
  have hf : ((convexHull ℝ S).extremePoints ℝ).Finite :=
    hS.subset extremePoints_convexHull_subset
  refine ⟨hf.toFinset, hf.coe_toFinset, ?_, ?_⟩
  · rw [hf.coe_toFinset]
    exact vertices_attain hS
  · intro R hR
    apply Finset.card_le_card
    intro v hv
    apply vertices_required (convex_convexHull ℝ _) hR
    exact hf.mem_toFinset.mp hv

end GSD.B21.FeasibleVertices
