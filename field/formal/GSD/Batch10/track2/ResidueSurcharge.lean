import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

namespace GSD10.ResidueSurcharge

/-- A zero-excess continuation preserves feasibility and adds its exact cost. -/
theorem padding {A : ℕ → ℚ → Prop} {p n : ℕ} {w rate : ℚ}
    (step : ∀ h c, A h c → A (h+p) (c+rate*p)) (hw : A n w) (k : ℕ) :
    A (n+p*k) (w+rate*(p*k:ℕ)) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    have z := step _ _ ih
    convert z using 1 <;> push_cast <;> ring

theorem optimum {A : ℕ → ℚ → Prop} {p L r : ℕ} {rate E : ℚ}
    (step : ∀ h c, A h c → A (h+p) (c+rate*p))
    (seed : A L (rate*L+E))
    (bound : ∀ h c, Nat.ModEq p L h → A h c → E ≤ c-rate*h)
    (same : Nat.ModEq p L r) (hr : L ≤ r) :
    A r (rate*r+E) ∧ ∀ c, A r c → rate*r+E ≤ c := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hr).1 same
  have er : r=L+p*k := by omega
  constructor
  · rw [er]
    convert padding step seed k using 1 <;> push_cast <;> ring
  · intro c hc
    linarith [bound r c same hc]

end GSD10.ResidueSurcharge
