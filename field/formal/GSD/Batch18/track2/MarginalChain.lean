import Mathlib.Tactic
namespace GSD18.MarginalChain
def hit {A : Type} [DecidableEq A] (a z : A) : ℚ := if a = z then 1 else 0
def pairMass {A : Type} [DecidableEq A] (c b : ℚ) (a v z : A) := c*(hit a z + hit v z)+b
theorem cancel_known {A : Type} [DecidableEq A] (c b : ℚ) (hc : c ≠ 0)
    (x y z : A) (h : ∀ a, pairMass c b x y a = pairMass c b x z a) : y = z := by
  by_contra ne
  have hh := h y
  simp [pairMass, hit, Ne.symm ne] at hh
  apply hc
  by_cases hx : x = y <;> simp [hx] at hh <;> linarith
theorem marginals_recover {A : Type} [DecidableEq A] (c b : ℚ) (hc : c ≠ 0)
    (u v : ℕ → A) (j : ℕ) (first : u 0 = v 0)
    (h : ∀ k < j, ∀ a, pairMass c b (u k) (u (k+1)) a = pairMass c b (v k) (v (k+1)) a) :
    ∀ k ≤ j, u k = v k := by
  intro k; induction k with
  | zero => intro; exact first
  | succ k ih =>
    intro hk
    have hk' : k < j := by omega
    apply cancel_known c b hc (u k)
    intro a
    rw [ih (by omega)]
    exact (ih (by omega)) ▸ h k hk' a
end GSD18.MarginalChain
