import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! BRG-053, stochastic boundary. On finite real mass rows, not observables,
the metric weights are reciprocals of reference masses. The 4-state example
is exactly the archived P:573–577. No thermodynamic interpretation is assumed. -/
namespace GSD30.ReverseSection
open scoped BigOperators

noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def push (p : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ := ∑ x, p x * K x y

def massPair (g u v : X → ℝ) : ℝ := ∑ x, u x * v x / g x

def reverse (g : X → ℝ) (h : Y → ℝ) (K : X → Y → ℝ) (y : Y) (x : X) : ℝ :=
  g x * K x y / h y

/-- This identity specifies which transpose and which metric are being used. -/
theorem weighted_adjoint (g : X → ℝ) (h : Y → ℝ) (hg : ∀ x, 0 < g x) (hh : ∀ y, 0 < h y)
    (K : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    massPair h (push p K) q = massPair g p (push q (reverse g h K)) := by
  unfold massPair push reverse
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  field_simp [ne_of_gt (hg x), ne_of_gt (hh y)]
  ring

/-- Stochasticity of this reverse uses h = gK and positive target reference. -/
theorem reverse_is_kernel (g : X → ℝ) (h : Y → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ y, 0 < h y) (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hpush : push g K = h) :
    (∀ y x, 0 ≤ reverse g h K y x) ∧ (∀ y, ∑ x, reverse g h K y x = 1) := by
  refine ⟨fun y x => div_nonneg (mul_nonneg (hg x) (hK x y)) (le_of_lt (hh y)), ?_⟩
  intro y
  simp only [reverse, ← Finset.sum_div]
  change push g K y / h y = 1
  rw [hpush, div_self (ne_of_gt (hh y))]

abbrev Raw := Bool × Bool
def observe (s : Raw) (a : Bool) : ℝ := if s.1 = a then 1 else 0
def g (_ : Raw) : ℝ := 1 / 4
def G (_ : Bool) : ℝ := 1 / 2
def kernel (s t : Raw) : ℝ := if s.1 = t.2 then 9 / 20 else 1 / 20
def coarseK (_ _ : Bool) : ℝ := 1 / 2
def lift (a : Bool) (s : Raw) : ℝ := if s.1 = a then 1 / 2 else 0

theorem stationary_four_state :
    (∀ s t, 0 ≤ kernel s t) ∧ (∀ s, ∑ t, kernel s t = 1) ∧
    (∑ s, g s = 1) ∧ push g kernel = g ∧ push g observe = G := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,h⟩ ⟨b,k⟩; cases a <;> cases k <;> norm_num [kernel]
  · rintro ⟨a,h⟩; cases a <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, kernel]
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, g]
  · funext t; rcases t with ⟨b,k⟩; cases k <;>
      norm_num [push, Fintype.sum_prod_type, Fintype.sum_bool, kernel, g]
  · funext b; cases b <;> norm_num [push, Fintype.sum_prod_type, Fintype.sum_bool, observe, g, G]

/-- Conditional reference weights g(s)/G(a) on each fibre and exact right inverse. -/
theorem conditional_section :
    lift = reverse g G observe ∧
    ∀ a b, push (lift a) observe b = (if a = b then 1 else 0) := by
  constructor
  · funext a s; rcases s with ⟨b,k⟩; cases a <;> cases b <;> norm_num [lift, reverse, g, G, observe]
  · intro a b; cases a <;> cases b <;>
      norm_num [push, lift, observe, Fintype.sum_prod_type, Fintype.sum_bool]

/-- PC = C Pbar for every raw input and every output block. -/
theorem forward_lumps : ∀ s b, push (kernel s) observe b = push (observe s) coarseK b := by
  rintro ⟨a,h⟩ b; cases a <;> cases b <;>
    norm_num [push, kernel, coarseK, observe, Fintype.sum_prod_type, Fintype.sum_bool]

/-- At the first raw state, LP has 9/20, while Pbar L has 1/4. -/
theorem section_fails :
    push (lift false) kernel (false,false) = 9/20 ∧
    push (coarseK false) lift (false,false) = 1/4 ∧
    ¬ (∀ a s, push (lift a) kernel s = push (coarseK a) lift s) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [push, lift, kernel, Fintype.sum_prod_type, Fintype.sum_bool]
  · norm_num [push, lift, coarseK, Fintype.sum_prod_type, Fintype.sum_bool]
  · intro e
    have he := e false (false,false)
    norm_num [push, lift, kernel, coarseK, Fintype.sum_prod_type, Fintype.sum_bool] at he

end
end GSD30.ReverseSection
