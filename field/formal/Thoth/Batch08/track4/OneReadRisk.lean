import Mathlib.Tactic
open scoped BigOperators
namespace CSC08.OneReadRisk
variable {O P : Type*} [Fintype O]

-- Fixed common comparator b, outcome probability w, conditional deployment
-- risk D with any setup charge incorporated; q selects the best safe action.
theorem information_nonnegative (w : O → ℝ) (hw : ∀ o, 0 ≤ w o)
    (D : O → P → ℝ) (q : O → P) (b : P)
    (choose : ∀ o, D o (q o) ≤ D o b)
    (S : ℝ) (calibrated : S = ∑ o, w o * D o b) :
    0 ≤ S - ∑ o, w o * D o (q o) := by
  rw [calibrated, sub_nonneg]
  exact Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (choose o) (hw o))

theorem strict_buy_iff (S expected cost : ℝ) :
    cost + expected < S ↔ cost < S - expected := by constructor <;> intro h <;> linarith

theorem horizon_cutoff (perTask acquisition horizon : ℝ) (h : 0 < perTask) :
    acquisition < horizon * perTask ↔ acquisition / perTask < horizon :=
  (div_lt_iff h).symm

-- Statewise floor (clairvoyant cost) holds for any response-dependent choice.
variable {T : Type*} [Fintype T]
theorem oracle_floor (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (K : T → O → ℝ) (hk : ∀ t o, 0 ≤ K t o)
    (norm : ∀ t, ∑ o, K t o = 1)
    (D : T → P → ℝ) (q : O → P) (lb : T → ℝ)
    (bound : ∀ t p, lb t ≤ D t p) (fee : ℝ) (nonneg : 0 ≤ fee) :
    (∑ t, w t * lb t) ≤ fee + ∑ t, w t * (∑ o, K t o * D t (q o)) := by
  have each : ∀ t, lb t ≤ ∑ o, K t o * D t (q o) := by
    intro t
    calc lb t = (∑ o, K t o) * lb t := by rw [norm,one_mul]
         _ = ∑ o, K t o * lb t := Finset.sum_mul _ _ _
         _ ≤ _ := Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (bound t (q o)) (hk t o))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => mul_le_mul_of_nonneg_left (each t) (hw t))
  linarith

-- Archive L29: joint masses (l,r) are left UNnormalized at each child.
-- The two safe policies respectively cost (5/4,7/4) and (7/4,5/4).
def stop (h l r : ℚ) : ℚ :=
  h * min ((5*l+7*r)/4) ((7*l+5*r)/4)

def opt (h : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, l, r => stop h l r
  | k+1,l,r => min (stop h l r)
      ((l+r)/8 + opt h k (3*l/4) (r/4) + opt h k (l/4) (3*r/4))

def forced (h : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, l,r => stop h l r
  | k+1,l,r => (l+r)/8 + forced h k (3*l/4) (r/4) + forced h k (l/4) (3*r/4)

theorem paid_option_counterexample :
    opt 6 0 (1/5) (4/5) = 81/10 ∧
    opt 6 1 (1/5) (4/5) = 81/10 ∧
    opt 6 2 (1/5) (4/5) = 1293/160 ∧
    forced 6 2 (1/5) (4/5) = 1306/160 ∧
    opt 5 2 (1/5) (4/5) = opt 5 0 (1/5) (4/5) := by
  norm_num [opt, forced, stop, min_def]

end CSC08.OneReadRisk
