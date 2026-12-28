import ProjectedLag

namespace Review.Directional
open GSD22.ProjectedLag
noncomputable section
-- Coordinates are constant, visible u=(1,1,-2), hidden v=(1,-1,0).
-- The generator is g(J/3-I) + (b/2) u vᵀ on column vectors.
def step (g b t : ℝ) (z : Vec) : Vec :=
  (z.1, Real.exp (-g*t)*(z.2.1 + b*t*z.2.2), Real.exp (-g*t)*z.2.2)
def flow (g b t : ℝ) (x : Vec) := raw (step g b t (coord x))
def gen (g b : ℝ) (x : Vec) : Vec :=
  let m := (x.1+x.2.1+x.2.2)/3
  let d := b*(x.1-x.2.1)/2
  (g*(m-x.1)+d,g*(m-x.2.1)+d,g*(m-x.2.2)-2*d)

variable (g b t : ℝ)
lemma inverse (z : Vec) : coord (raw z) = z := by
  ext <;> simp [coord,raw] <;> ring

theorem initial (x : Vec) : flow g b 0 x = x := by
  ext <;> simp [flow,step,coord,raw] <;> ring

theorem compose (s : ℝ) (x : Vec) :
    flow g b s (flow g b t x) = flow g b (s+t) x := by
  unfold flow
  rw [inverse]
  ext <;> simp [step,raw,mul_add,Real.exp_add] <;> ring

theorem derivative (x : Vec) :
    HasDerivAt (fun s => flow g b s x) (gen g b (flow g b t x)) t := by
  let z := coord x
  have he : HasDerivAt (fun s : ℝ => Real.exp (-g*s)) (Real.exp (-g*t)*(-g)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-g)).exp
  have ha := hasDerivAt_const t z.1
  have hb := he.mul ((hasDerivAt_const t z.2.1).add
    (((hasDerivAt_id t).const_mul b).mul_const z.2.2))
  have hc := he.mul_const z.2.2
  have h := (((ha.add hb).add hc).prod (((ha.add hb).sub hc).prod (ha.sub (hb.const_mul 2))))
  convert h using 1
  ext <;> dsimp [gen,flow,raw,step,z] <;> ring

theorem stationary (x : Vec) (c : ℝ) :
    (flow g b t x).1+(flow g b t x).2.1+(flow g b t x).2.2=x.1+x.2.1+x.2.2 ∧
    flow g b t (c,c,c) = (c,c,c) := by
  constructor
  · dsimp [flow,step,coord,raw]; ring
  ext <;> dsimp [flow,step,coord,raw] <;> ring

theorem positive_rates (h : 3*|b| < g) :
    0 < (gen g b (0,1,0)).1 ∧ 0 < (gen g b (0,0,1)).1 ∧
    0 < (gen g b (1,0,0)).2.1 ∧ 0 < (gen g b (0,0,1)).2.1 ∧
    0 < (gen g b (1,0,0)).2.2 ∧ 0 < (gen g b (0,1,0)).2.2 := by
  dsimp [gen]
  have h1 := le_abs_self b
  have h2 := neg_le_abs b
  repeat' first | constructor | linarith

theorem compressed (x : Vec) :
    project (flow g b t (project x)) = project (flow g 0 t (project x)) := by
  ext <;> dsimp [project,flow,step,raw,coord] <;> ring

theorem hidden (hb : b ≠ 0) (ht : 0 < t) :
    project (1,-1,0) = project (0,0,0) ∧
    project (flow g b t (1,-1,0)) ≠ project (flow g b t (0,0,0)) := by
  constructor
  · norm_num [project]
  intro e
  have a := congrArg Prod.fst e
  have bad : Real.exp (-g*t)*b*t = 0 := by
    dsimp [project,flow,step,raw,coord] at a
    linear_combination a
  exact (mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hb) ht.ne') bad

theorem distinct_starts (hb : b ≠ 0) (ht : 0 < t) :
    project (1,0,0) = project (0,1,0) ∧
    project (flow g b t (1,0,0)) ≠ project (flow g b t (0,1,0)) := by
  constructor
  · norm_num [project]
  intro e
  have a := congrArg Prod.fst e
  have bad : Real.exp (-g*t)*b*t = 0 := by
    dsimp [project,flow,step,raw,coord] at a
    linear_combination a
  exact (mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hb) ht.ne') bad

theorem composition (s : ℝ) (x : Vec) :
    project (flow g b s (project (flow g b t (project x)))) =
    project (flow g b (s+t) (project x)) := by
  have h : project (flow g b t (project x)) = flow g b t (project x) := by
    ext <;> dsimp [project,flow,step,coord,raw] <;> ring
  rw [h, compose]

theorem positivity (h : 3*|b| < g) (ht : 0 ≤ t) (x : Vec)
    (hx : PositiveCone x) : PositiveCone (flow g b t x) := by
  obtain ⟨i,j,k⟩ := x
  obtain ⟨hi,hj,hk⟩ := hx
  let e := Real.exp (-g*t)
  have he : 0 < e := Real.exp_pos _
  have r : 0 ≤ 1 - e - g*t*e := by
    have m := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (g*t)) he.le
    have a : Real.exp (g*t) * e = 1 := by simp [e,← Real.exp_add]
    rw [a] at m
    linarith
  have h1 := le_abs_self b
  have h2 := neg_le_abs b
  have c : 0 ≤ (1-e)/3 := by
    have hg : 0 ≤ g := by linarith
    linarith [mul_nonneg (mul_nonneg hg ht) he.le]
  have up : 0 ≤ (1-e)/3 + b*t*e := by
    linarith [mul_nonneg (show 0 ≤ g + 3*b by linarith) (mul_nonneg ht he.le)]
  have dn : 0 ≤ (1-e)/3 - b*t*e := by
    linarith [mul_nonneg (show 0 ≤ g - 3*b by linarith) (mul_nonneg ht he.le)]
  have u : 0 ≤ (1-e)/3 + b*t*e/2 := by linarith
  have d : 0 ≤ (1-e)/3 - b*t*e/2 := by linarith
  change 0 ≤ i at hi
  change 0 ≤ j at hj
  change 0 ≤ k at hk
  have A := add_nonneg (add_nonneg (mul_nonneg u hi) (mul_nonneg d hj)) (mul_nonneg c hk)
  have B := add_nonneg (add_nonneg (mul_nonneg dn hi) (mul_nonneg up hj)) (mul_nonneg c hk)
  unfold PositiveCone
  dsimp only [flow,step,raw,coord]
  refine ⟨?_,?_,?_⟩
  · convert add_nonneg (mul_nonneg he.le hi) A using 1; dsimp only [e]; ring
  · convert add_nonneg (mul_nonneg he.le hj) A using 1; dsimp only [e]; ring
  · convert add_nonneg (mul_nonneg he.le hk) B using 1; dsimp only [e]; ring

#print axioms positivity
#print axioms composition
#print axioms distinct_starts
#print axioms initial
#print axioms compose
#print axioms derivative
#print axioms stationary
#print axioms positive_rates
#print axioms compressed
#print axioms hidden
end
end Review.Directional
