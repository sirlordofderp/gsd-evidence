import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

namespace GSD10.ResidueThreshold

theorem pad {S : ℕ → Prop} {p L : ℕ} (step : ∀ x, S x → S (x+p))
    (seed : S L) (k : ℕ) : S (L+p*k) := by
  induction k with
  | zero => simpa using seed
  | succ k ih => simpa [Nat.mul_succ, Nat.add_assoc] using step (L+p*k) ih

theorem phase_iff {S : ℕ → Prop} {p L r : ℕ} (step : ∀ x, S x → S (x+p))
    (seed : S L) (least : ∀ x, S x → Nat.ModEq p L x → L ≤ x)
    (same : Nat.ModEq p L r) : S r ↔ L ≤ r := by
  constructor
  · exact fun h => least r h same
  · intro h
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' h).1 same
    have e : r=L+p*k := by omega
    rw [e]
    exact pad step seed k

end GSD10.ResidueThreshold
