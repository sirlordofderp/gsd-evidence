import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CSC17.CompletionReversal

/-- Safe policies query a or b first; the other two worlds entail cost two. -/
def firstA (a b c : ℚ) := a + 2*b + 2*c
def firstB (a b c : ℚ) := 2*a + b + 2*c

theorem preference_iff (a b c : ℚ) : firstA a b c < firstB a b c ↔ b < a := by
  unfold firstA firstB
  constructor <;> intro h <;> linarith

/-- Known positive total completion mass does not change the sign of
the weighted difference. In the archived model λ is per-world completion. -/
theorem complete_preference_iff (a b c x y z : ℚ)
    (h : 0 < a*x+b*y+c*z) :
    let m := a*x+b*y+c*z
    firstA (a*x/m) (b*y/m) (c*z/m) < firstB (a*x/m) (b*y/m) (c*z/m) ↔ b*y < a*x := by
  dsimp only
  rw [preference_iff]
  exact div_lt_div_right h

theorem completion_reverses :
    firstA (6/10) (3/10) (1/10) = 14/10 ∧
    firstB (6/10) (3/10) (1/10) = 17/10 ∧
    firstB (3/23) (15/23) (5/23) < firstA (3/23) (15/23) (5/23) ∧
    (6/10 : ℚ) * (1/10) / ((6/10)*(1/10)+3/10+1/10) = 3/23 ∧
    (3/10 : ℚ) / ((6/10)*(1/10)+3/10+1/10) = 15/23 ∧
    (1/10 : ℚ) / ((6/10)*(1/10)+3/10+1/10) = 5/23 := by
  norm_num [firstA,firstB]

theorem goal_frequency_alias :
    (6/10 + 3/10 : ℚ) = 3/10 + 6/10 ∧
    firstA (6/10) (3/10) (1/10) < firstB (6/10) (3/10) (1/10) ∧
    firstB (3/10) (6/10) (1/10) < firstA (3/10) (6/10) (1/10) := by
  norm_num [firstA,firstB]

end CSC17.CompletionReversal
