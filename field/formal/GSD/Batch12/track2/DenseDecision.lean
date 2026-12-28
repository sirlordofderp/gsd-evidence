import Mathlib.Tactic

namespace GSD12.DenseDecision

/-- A depth-bounded classical kernel on independent Bernoulli observations.
Leaves encode the randomized probability of a yes answer, not a supplied classifier. -/
inductive Tree where
  | leaf : ℝ → Tree
  | read : Tree → Tree → Tree

def yesMass : Tree → ℝ → ℝ
  | .leaf a, _ => a
  | .read l r, p => (1-p)*yesMass l p + p*yesMass r p

theorem finite_continuous (t : Tree) : Continuous (yesMass t) := by
  induction t with
  | leaf a => exact continuous_const
  | read l r hl hr =>
    exact ((continuous_const.sub continuous_id).mul hl).add (continuous_id.mul hr)

theorem ceiling_on_dense {X : Type*} [TopologicalSpace X] {s : Set X}
    (h : Dense s) {f : X → ℝ} (hf : Continuous f) (d : ℝ)
    (bound : ∀ x ∈ s, f x ≤ d) (x : X) : f x ≤ d := by
  have sub : s ⊆ {z | f z ≤ d} := bound
  exact (closure_minimal sub (isClosed_le hf continuous_const)) (h x)

theorem finite_error_floor {X : Type*} [TopologicalSpace X] [Nonempty X]
    {s : Set X} (hd : Dense s) (hc : Dense sᶜ) (f : X → ℝ) (hf : Continuous f)
    (d : ℝ) (yes : ∀ x ∈ s, 1-f x ≤ d) (no : ∀ x ∈ sᶜ, f x ≤ d) :
    1/2 ≤ d := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  have hy := ceiling_on_dense hd (continuous_const.sub hf) d yes x
  have hn := ceiling_on_dense hc hf d no x
  change 1-f x ≤ d at hy
  linarith

/-- Pointwise eventual stopping suffices; no uniform stopping time is assumed. -/
theorem stopping_error_floor {X : Type*} [TopologicalSpace X] [Nonempty X]
    {s : Set X} (hd : Dense s) (hc : Dense sᶜ) (y n : ℕ → X → ℝ)
    (hy : ∀ k, Continuous (y k)) (hn : ∀ k, Continuous (n k))
    (d : ℝ) (badY : ∀ k x, x ∈ sᶜ → y k x ≤ d)
    (badN : ∀ k x, x ∈ s → n k x ≤ d)
    (stops : ∀ x ε, 0 < ε → ∃ k, 1-ε < y k x + n k x) :
    1/2 ≤ d := by
  by_contra! h
  let x : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨k,hk⟩ := stops x (1-2*d) (by linarith)
  have a := ceiling_on_dense hc (hy k) d (badY k) x
  have b := ceiling_on_dense hd (hn k) d (badN k) x
  linarith

end GSD12.DenseDecision
