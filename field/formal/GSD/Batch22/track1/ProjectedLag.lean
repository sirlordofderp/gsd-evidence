import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/- Canonical T027, nonreversible three-state counterexample (line 325).
   Functions on the three states are real triples. The center/visible/hidden
   coordinates use 1=(1,1,1), u=(1,1,-2), v=(1,-1,0) respectively. -/
namespace GSD22.ProjectedLag

abbrev Vec := ℝ × ℝ × ℝ

def raw (m : Vec) : Vec := (m.1 + m.2.1 + m.2.2, m.1 + m.2.1 - m.2.2, m.1 - 2 * m.2.1)

noncomputable def coord (x : Vec) : Vec :=
  ((x.1+x.2.1+x.2.2)/3, (x.1+x.2.1-2*x.2.2)/6, (x.1-x.2.1)/2)

private theorem raw_coord (x : Vec) : raw (coord x) = x := by
  rcases x with ⟨a,b,c⟩
  apply Prod.ext; · dsimp [raw,coord]; ring
  apply Prod.ext <;> dsimp [raw,coord] <;> ring

private theorem coord_raw (m : Vec) : coord (raw m) = m := by
  rcases m with ⟨a,b,c⟩
  apply Prod.ext; · dsimp [raw,coord]; ring
  apply Prod.ext <;> dsimp [raw,coord] <;> ring

/-- Q=(11ᵀ/3)-I+v uᵀ/12, in the original state coordinates. -/
noncomputable def rate (x : Vec) : Vec :=
  ((-7*x.1+5*x.2.1+2*x.2.2)/12,
   (3*x.1-9*x.2.1+6*x.2.2)/12,
   (4*x.1+4*x.2.1-8*x.2.2)/12)

noncomputable def modes (t : ℝ) (m : Vec) : Vec :=
  (m.1, Real.exp (-t)*m.2.1, Real.exp (-t)*(m.2.2+t*(m.2.1/2)))

noncomputable def lag (t : ℝ) (x : Vec) : Vec := raw (modes t (coord x))

/-- The uniform-equilibrium orthogonal projection averages states 1 and 2. -/
noncomputable def project (x : Vec) : Vec :=
  ((x.1+x.2.1)/2, (x.1+x.2.1)/2, x.2.2)

noncomputable def seenLag (t : ℝ) (x : Vec) : Vec := project (lag t (project x))

private theorem lag_raw (t : ℝ) (m : Vec) : lag t (raw m) = raw (modes t m) := by
  simp [lag,coord_raw]

private theorem project_raw (m : Vec) : project (raw m) = raw (m.1,m.2.1,0) := by
  apply Prod.ext; · dsimp [project,raw]; ring
  apply Prod.ext
  · dsimp [project,raw]; ring
  · rfl

theorem lag_zero (x : Vec) : lag 0 x = x := by
  simpa [lag,modes] using raw_coord x

theorem lag_add (s t : ℝ) (x : Vec) : lag s (lag t x) = lag (s+t) x := by
  unfold lag
  rw [coord_raw]
  apply congrArg raw
  apply Prod.ext; · rfl
  apply Prod.ext <;> dsimp [modes] <;> rw [neg_add, Real.exp_add] <;> ring

/-- The displayed family solves the backward equation, not just its discrete
    semigroup law. Thus the infinitesimal rates belong to this same family. -/
theorem lag_derivative (t : ℝ) (x : Vec) :
    HasDerivAt (fun s => lag s x) (rate (lag t x)) t := by
  let a := (coord x).1
  let b := (coord x).2.1
  let c := (coord x).2.2
  have ha := hasDerivAt_const t a
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    convert ((hasDerivAt_id t).neg.exp) using 1; simp
  have hb := he.mul_const b
  have hc0 := (hasDerivAt_const t c).add ((hasDerivAt_id t).mul_const (b/2))
  have hc := he.mul hc0
  have h := (((ha.add hb).add hc).prod (((ha.add hb).sub hc).prod (ha.sub (hb.const_mul 2))))
  convert h using 1
  apply Prod.ext; · dsimp [rate,lag,raw,modes,a,b,c]; ring
  apply Prod.ext <;> dsimp [rate,lag,raw,modes,a,b,c] <;> ring

/-- Uniform equilibrium is invariant; constants are fixed at every lag. -/
theorem uniform_and_constant (t : ℝ) (x : Vec) (k : ℝ) :
    (lag t x).1+(lag t x).2.1+(lag t x).2.2 = x.1+x.2.1+x.2.2 ∧
    lag t (k,k,k) = (k,k,k) := by
  constructor
  · dsimp [lag,raw,modes,coord]; ring
  · apply Prod.ext; · dsimp [lag,raw,modes,coord]; ring
    apply Prod.ext <;> dsimp [lag,raw,modes,coord] <;> ring

def PositiveCone (x : Vec) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2

/-- Real Markov parameters matter: positivity is proved only for t≥0. -/
theorem lag_positive {t : ℝ} (ht : 0 ≤ t) {x : Vec} (hx : PositiveCone x) :
    PositiveCone (lag t x) := by
  rcases x with ⟨a,b,c⟩
  rcases hx with ⟨ha,hb,hc⟩
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  change 0 ≤ c at hc
  let e := Real.exp (-t)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hs : 0 ≤ 1 - e - t*e := by
    have u := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) he
    have hh : Real.exp t * e = 1 := by simp [e,← Real.exp_add]
    rw [hh] at u
    linarith
  -- Decompose as e·I + t e·(I+Q) + (1-e-t e)·mean.
  have h1 : 0 ≤ e*a+t*e*((5*a+5*b+2*c)/12)+(1-e-t*e)*((a+b+c)/3) := by positivity
  have h2 : 0 ≤ e*b+t*e*((3*a+3*b+6*c)/12)+(1-e-t*e)*((a+b+c)/3) := by positivity
  have h3 : 0 ≤ e*c+t*e*((4*a+4*b+4*c)/12)+(1-e-t*e)*((a+b+c)/3) := by positivity
  refine ⟨?_,?_,?_⟩
  · convert h1 using 1; dsimp [lag,raw,modes,coord,e]; ring
  · convert h2 using 1; dsimp [lag,raw,modes,coord,e]; ring
  · convert h3 using 1; dsimp [lag,raw,modes,coord,e]; ring

private theorem seen_raw (t : ℝ) (m : Vec) :
    seenLag t (raw m) = raw (m.1,Real.exp (-t)*m.2.1,0) := by
  unfold seenLag
  rw [project_raw, lag_raw, project_raw]
  rfl

theorem projected_zero (x : Vec) : seenLag 0 x = project x := by
  rw [← raw_coord x,seen_raw,project_raw]
  simp

/-- For positive time the lag moves u out of the block-constant subspace,
    despite the exact observed semigroup law. -/
theorem visible_splits {t : ℝ} (ht : 0 < t) :
    0 < (lag t (1,1,-2)).1 - (lag t (1,1,-2)).2.1 := by
  have h : (lag t (1,1,-2)).1 - (lag t (1,1,-2)).2.1 = Real.exp (-t)*t := by
    dsimp [lag,raw,modes,coord]; ring
  rw [h]
  exact mul_pos (Real.exp_pos _) ht

theorem projected_semigroup (s t : ℝ) (x : Vec) :
    seenLag s (seenLag t x) = seenLag (s+t) x := by
  conv_lhs => rw [← raw_coord x,seen_raw,seen_raw]
  conv_rhs => rw [← raw_coord x,seen_raw]
  rw [neg_add, Real.exp_add,mul_assoc]

/-- A block-constant indicator detects different escape rates. Unequal reciprocal
    entries also directly witness failure of uniform detailed balance. -/
theorem unequal_rates :
    (rate (0,0,1)).1 = 1/6 ∧ (rate (0,0,1)).2.1 = 1/2 ∧
    (rate (0,0,1)).1 ≠ (rate (0,0,1)).2.1 ∧
    (rate (0,1,0)).1 ≠ (rate (1,0,0)).2.1 := by norm_num [rate]

/-- Concrete joint statement: every observed lag composes exactly, while
    strong lumpability for blocks {1,2} and {3} already fails at the rates. -/
theorem projected_semigroup_not_lumpable :
    (∀ s t : ℝ, ∀ x : Vec, seenLag s (seenLag t x) = seenLag (s+t) x) ∧
    (rate (0,0,1)).1 ≠ (rate (0,0,1)).2.1 :=
  ⟨projected_semigroup,unequal_rates.2.2.1⟩

end GSD22.ProjectedLag
