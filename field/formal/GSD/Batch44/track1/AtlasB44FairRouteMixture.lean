import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! REV-006, the correction's two conditional optimal losses are premises.
The decoder may depend on the observed route. The fair average is a
different quantity from either conditional loss. -/
namespace GSD44.FairRouteMixture
open scoped BigOperators

abbrev Route := Bool × Bool

def together (r : Route) : Prop := r.1 = r.2
noncomputable def fairMean (f : Route → ℝ) : ℝ := (1/4) * ∑ r, f r

noncomputable def conditional (r : Route) : ℝ :=
  if r.1 = r.2 then 3/8 else 1/2

theorem fair_co_cluster_probability :
    fairMean (fun r => if r.1 = r.2 then 1 else 0) = 1/2 := by
  norm_num [fairMean,Fintype.sum_prod_type,Fintype.sum_bool]

theorem fair_mixture_of_supplied_conditionals :
    fairMean conditional = 7/16 := by
  norm_num [fairMean,conditional,Fintype.sum_prod_type,Fintype.sum_bool]

theorem exact_known_route_minimum {D : Type*} (loss : Route → D → ℝ)
    (lower : ∀ r d, conditional r ≤ loss r d)
    (attains : ∀ r, ∃ d, loss r d = conditional r) :
    (∀ choose : Route → D, 7/16 ≤ fairMean (fun r => loss r (choose r))) ∧
    ∃ choose : Route → D,
      (∀ r, loss r (choose r) = conditional r) ∧
      fairMean (fun r => loss r (choose r)) = 7/16 := by
  constructor
  · intro choose
    rw [← fair_mixture_of_supplied_conditionals]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ => lower r (choose r)) (by norm_num)
  · classical
    let choose (r : Route) := Classical.choose (attains r)
    have ok (r : Route) : loss r (choose r) = conditional r :=
      Classical.choose_spec (attains r)
    exact ⟨choose,ok,by simpa only [ok] using fair_mixture_of_supplied_conditionals⟩

end GSD44.FairRouteMixture
