import Mathlib.Tactic
namespace CSC08.LengthThreshold

-- Vertical index of the completely labelled threshold path. A terminal loop
-- is legal only at k; forward/backward traversals are both supplied.
def Step (k x y : ℕ) : Prop :=
  (y = x + 1 ∧ y ≤ k) ∨ (x = y + 1 ∧ x ≤ k) ∨ (x = k ∧ y = k)

inductive Walk (k : ℕ) : ℕ → ℕ → ℕ → Prop
| nil (x : ℕ) : Walk k 0 x x
| cons {n x y z : ℕ} : Step k x y → Walk k n y z → Walk k (n+1) x z

theorem displacement {k n x z : ℕ} (h : Walk k n x z) : z ≤ x+n := by
  induction h with
  | nil => omega
  | cons hs _ ih =>
    rcases hs with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,f⟩ <;> omega

theorem terminal_padding (k n : ℕ) : Walk k n k k := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons (Or.inr (Or.inr ⟨rfl,rfl⟩)) ih

theorem reach_with_surplus (k x d e : ℕ) (hx : x+d=k) :
    Walk k (d+e) x k := by
  induction d generalizing x with
  | zero =>
    have : x=k := by omega
    subst x
    simpa using terminal_padding k e
  | succ d ih =>
    have hy : x + 1 + d = k := by omega
    have h := Walk.cons (n := d+e) (x := x) (y := x+1)
        (Or.inl ⟨rfl,by omega⟩ : Step k x (x+1)) (ih (x+1) hy)
    convert h using 1; omega

theorem threshold_iff (k n : ℕ) : Walk k n 0 k ↔ k ≤ n := by
  constructor
  · intro h; simpa using displacement h
  · intro h
    have q := reach_with_surplus k 0 k (n-k) (by omega)
    convert q using 1; omega

end CSC08.LengthThreshold
