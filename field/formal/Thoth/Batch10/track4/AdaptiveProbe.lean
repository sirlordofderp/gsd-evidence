import Mathlib.Data.Fintype.Basic
namespace CSC10.AdaptiveProbe
/-- Four reset worlds with three available exact readouts. -/
def bit (w : Fin 4) (q : Fin 3) : Bool :=
  if q.val = 0 then decide (2 ≤ w.val) else
  if q.val = 1 then decide (1 ≤ w.val) else decide (w.val = 3)
def goal (w : Fin 4) : Bool := decide (w.val = 1 ∨ w.val = 3)
def pairFits (q r : Fin 3) : Prop :=
  ∀ u v : Fin 4, bit u q = bit v q → bit u r = bit v r → goal u = goal v

theorem adaptive_exact : ∀ w : Fin 4,
    bit w (if bit w 0 then 2 else 1) = goal w := by decide

theorem no_fixed_pair : ∀ q r : Fin 3, ¬ pairFits q r := by
  unfold pairFits
  decide

theorem triple_exact : ∀ u v : Fin 4, (∀ q, bit u q = bit v q) → goal u = goal v := by decide

theorem only_switch_can_start : ∀ q : Fin 3, q ≠ 0 → ∀ q₀ q₁ : Fin 3,
    ∃ u v : Fin 4, bit u q = bit v q ∧
      bit u (if bit u q then q₁ else q₀) = bit v (if bit v q then q₁ else q₀) ∧
      goal u ≠ goal v := by decide
end CSC10.AdaptiveProbe
