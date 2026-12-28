import Mathlib.Tactic

/-! V6-C2: only the direct edge, the two-edge path and their stated fusion,
in the explicit bounded and independent fair endpoint models. -/
namespace GSD44.EndpointContracts

inductive Route where
  | direct
  | path
  | fused

def edges : Route → ℕ
  | .direct => 1
  | .path => 2
  | .fused => 3

noncomputable def blend (w a b c : ℝ) : ℝ := w * a + (1 - w) * (b + c)

noncomputable def error : Route → ℝ → ℝ → ℝ → ℝ
  | .direct, a, _, _ => a
  | .path, _, b, c => b + c
  | .fused, a, b, c => blend (9/17) a b c

/-- The named readings of the difference z-x are the direct edge and a
two-edge path through y. The two sets of edges are disjoint. -/
theorem readings_cancel (x y z a b c : ℝ) :
    (z-x+a) - (z-x) = a ∧
    ((y-x+b)+(z-y+c)) - (z-x) = b+c ∧
    blend (9/17) (z-x+a) (y-x+b) (z-y+c) - (z-x) = error .fused a b c := by
  change (z-x+a) - (z-x) = a ∧
    ((y-x+b)+(z-y+c)) - (z-x) = b+c ∧
    blend (9/17) (z-x+a) (y-x+b) (z-y+c) - (z-x) = blend (9/17) a b c
  unfold blend
  constructor
  · ring
  constructor <;> ring

noncomputable def mean8 (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (f 2 (3/2) (3/2) + f 2 (3/2) (-(3/2)) + f 2 (-(3/2)) (3/2) +
   f 2 (-(3/2)) (-(3/2)) + f (-2) (3/2) (3/2) + f (-2) (3/2) (-(3/2)) +
   f (-2) (-(3/2)) (3/2) + f (-2) (-(3/2)) (-(3/2))) / 8

noncomputable def mse (r : Route) : ℝ := mean8 fun a b c => (error r a b c)^2

/-- All eight sign triples have probability 1/8 (the product of the three
fair endpoint laws). Zero means identify second moments with variances. -/
theorem independent_endpoint_moments :
    mean8 (error .direct) = 0 ∧ mean8 (error .path) = 0 ∧
    mse .direct = 4 ∧ mse .path = 9/2 := by
  norm_num [mean8, mse, error]

/-- Exact covariance cancellation and minimization over all scalar weights. -/
theorem blend_mse_formula (w : ℝ) :
    mean8 (fun a b c => (blend w a b c)^2) = 36/17 + (17/2)*(w-9/17)^2 := by
  unfold mean8 blend
  ring

theorem blend_unique_minimum (w : ℝ) :
    36/17 ≤ mean8 (fun a b c => (blend w a b c)^2) ∧
    (mean8 (fun a b c => (blend w a b c)^2) = 36/17 ↔ w = 9/17) := by
  rw [blend_mse_formula]
  refine ⟨by nlinarith [sq_nonneg (w - 9/17)], ?_⟩
  constructor
  · intro h
    have hz : (w - 9/17)^2 = 0 := by linarith
    rcases mul_eq_zero.mp (by simpa only [pow_two] using hz) with h' | h' <;> linarith
  · rintro rfl
    norm_num

theorem inverse_variance_choice :
    ((1/4) / ((1/4) + (1/(9/2))) : ℝ) = 9/17 ∧
    ((1/(9/2)) / ((1/4) + (1/(9/2))) : ℝ) = 8/17 ∧
    mse .fused = 36/17 ∧ mse .fused < mse .direct ∧ mse .fused < mse .path := by
  have h : mse .fused = 36/17 := by
    change mean8 (fun a b c => (blend (9/17) a b c)^2) = _
    rw [blend_mse_formula]
    norm_num
  have ⟨_,_,hd,hp⟩ := independent_endpoint_moments
  rw [h, hd, hp]
  norm_num

noncomputable def worst : Route → ℝ
  | .direct => 2
  | .path => 3
  | .fused => 42/17

/-- Both the upper bounds and a common allowed attainment witness are part
of this statement. The box assumes no extra restrictions from priors. -/
theorem attained_worst (r : Route) :
    (∀ a b c : ℝ, |a| ≤ 2 → |b| ≤ 3/2 → |c| ≤ 3/2 →
       |error r a b c| ≤ worst r) ∧ |error r 2 (3/2) (3/2)| = worst r := by
  constructor
  · intro a b c ha hb hc
    cases r with
    | direct => exact ha
    | path =>
      change |b+c| ≤ 3
      have habs := abs_add b c
      linarith
    | fused =>
      rw [abs_le] at ha hb hc ⊢
      change -(42/17) ≤ (9/17)*a + (1-9/17)*(b+c) ∧
        (9/17)*a + (1-9/17)*(b+c) ≤ 42/17
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  · cases r <;> norm_num [error, blend, worst]

theorem fusion_loses_under_worst : worst .direct < worst .fused := by
  norm_num [worst]

/-- At the same error tolerance 3/2, the three-read fusion is the only
admissible listed estimate for RMS error, while none qualifies for worst
error. No claim about estimators outside the listed routes is made. -/
theorem fixed_route_resource_gap :
    (∀ r, mse r ≤ (3/2)^2 ↔ edges r = 3) ∧ (∀ r, ¬ worst r ≤ 3/2) := by
  have ⟨_,_,hd,hp⟩ := independent_endpoint_moments
  have ⟨_,_,hf,_,_⟩ := inverse_variance_choice
  constructor
  · intro r
    cases r <;> norm_num [edges, hd, hp, hf]
  · intro r
    cases r <;> norm_num [worst]

end GSD44.EndpointContracts
