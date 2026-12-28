import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Canonical T014, loss-potential constraints. Paths are typed by their actual
endpoint and length-weight, not by a reachability premise alone. -/
namespace GSD27.LossPotentials

variable {V : Type*}

/-- arc i j a records a directed edge of real loss a. Equal-weight parallel
edges carry the same inequality; different weights are not collapsed. -/
inductive Path (arc : V → V → ℝ → Prop) : V → V → ℝ → Prop where
  | nil (i) : Path arc i i 0
  | cons {i j k a c} : arc i j a → Path arc j k c → Path arc i k (a + c)

def EdgeOK (arc : V → V → ℝ → Prop) (u : V → ℝ) : Prop :=
  ∀ {i j a}, arc i j a → u i - u j ≤ a

/-- Telescoping edge feasibility is equivalent to bounding every finite walk. -/
theorem edge_iff_paths (arc : V → V → ℝ → Prop) (u : V → ℝ) :
    EdgeOK arc u ↔ ∀ {i j c}, Path arc i j c → u i - u j ≤ c := by
  constructor
  · intro he i j c walk
    induction walk with
    | nil i => simp
    | cons e _ ih => linarith [he e]
  · intro h i j a e
    have hp : Path arc i j (a + 0) := .cons e (.nil j)
    simpa using h hp

/-- The shortest costs are explicitly assumed attained and bounded above by every
walk cost. No shortest-path algorithm or strong-connectivity test is assumed. -/
theorem edge_iff_shortest (arc : V → V → ℝ → Prop) (u : V → ℝ)
    (d : V → V → ℝ) (att : ∀ i j, Path arc i j (d i j))
    (lower : ∀ {i j c}, Path arc i j c → d i j ≤ c) :
    EdgeOK arc u ↔ ∀ i j, u i - u j ≤ d i j := by
  rw [edge_iff_paths]
  exact ⟨fun hp i j => hp (att i j), fun h _ _ _ w => (h _ _).trans (lower w)⟩

/-- In a zero-loss strongly connected component the potential cannot vary. -/
theorem zero_round_trip_forces_agreement (arc : V → V → ℝ → Prop) (u : V → ℝ)
    (ok : EdgeOK arc u) {i j : V} (fwd : Path arc i j 0) (bwd : Path arc j i 0) :
    u i = u j := by
  have hf := (edge_iff_paths arc u).1 ok fwd
  have hb := (edge_iff_paths arc u).1 ok bwd
  linarith

/-- Every named move on the ring crosses to the other vertex. -/
def endpoint : Bool → ℕ → Bool
  | x, 0 => x
  | x, n+1 => endpoint (!x) n

noncomputable def contrast (a : Bool → ℝ) : Bool → ℕ → ℝ
  | _, 0 => 1
  | x, n+1 => a x * contrast a (!x) n

noncomputable def table (x : Bool) : ℝ := if x then 1 else 0

/-- Even knowing every closed-walk contrast from both starting vertices does
not tell us which one-step channel perfectly transmits. This enumerates walks
by the actual start and number of moves, without assuming each is a full lap. -/
theorem zero_gain_ring :
    (∀ x n, endpoint x n = x →
      contrast table x n = contrast (fun b => table (!b)) x n) ∧
      contrast table true 1 = 1 ∧ contrast (fun b => table (!b)) true 1 = 0 := by
  constructor
  · intro x n h
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => cases x <;> simp [endpoint] at h
      | succ n => cases x <;> simp [contrast, table]
  · simp [contrast, table]

end GSD27.LossPotentials
