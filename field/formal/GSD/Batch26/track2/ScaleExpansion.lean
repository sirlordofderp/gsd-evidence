import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GSD26.ScaleExpansion
noncomputable section

@[ext] structure V where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

inductive I | a | b | c | d

def atI (x : V) : I → ℝ
  | .a => x.a | .b => x.b | .c => x.c | .d => x.d

def dot (x y : V) : ℝ := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def ones : V := ⟨1,1,1,1⟩

/-- Exact integer numerators of the two Markov kernels. -/
def row : Bool → I → V
  | false,.a => ⟨10,8,8,6⟩ | false,.b => ⟨8,10,6,8⟩
  | false,.c => ⟨8,6,10,8⟩ | false,.d => ⟨6,8,8,10⟩
  | true,.a => ⟨11,7,7,7⟩ | true,.b => ⟨7,11,7,7⟩
  | true,.c => ⟨7,7,7,11⟩ | true,.d => ⟨7,7,11,7⟩

def kernel (s : Bool) (i j : I) : ℝ := atI (row s i) j / 32

theorem positive_symmetric (s : Bool) (i j : I) :
    0 < kernel s i j ∧ kernel s i j = kernel s j i := by
  cases s <;> cases i <;> cases j <;> norm_num [kernel, row, atI]

theorem row_stochastic (s : Bool) (i : I) :
    kernel s i I.a + kernel s i I.b + kernel s i I.c + kernel s i I.d = 1 := by
  cases s <;> cases i <;> norm_num [kernel, row, atI]

theorem uniform_stationary (s : Bool) (j : I) :
    (1/4 : ℝ) * (kernel s I.a j + kernel s I.b j + kernel s I.c j + kernel s I.d j) = 1/4 := by
  rw [(positive_symmetric s I.a j).2,(positive_symmetric s I.b j).2,
    (positive_symmetric s I.c j).2,(positive_symmetric s I.d j).2,row_stochastic]
  ring

def step (s : Bool) (x : V) : V :=
  ⟨dot (row s .a) x/32,dot (row s .b) x/32,dot (row s .c) x/32,dot (row s .d) x/32⟩

/-- Coordinates in the four normalized Hadamard directions. -/
def chart (x : V) : V :=
  ⟨(x.a+x.b+x.c+x.d)/2,(x.a+x.b-x.c-x.d)/2,
   (x.a-x.b+x.c-x.d)/2,(x.a-x.b-x.c+x.d)/2⟩

theorem chart_inverse (x : V) : chart (chart x) = x := by
  ext <;> simp [chart] <;> ring

def modes : Bool → V → V
  | false,x => ⟨x.a,x.b/8,x.c/8,0⟩
  | true,x => ⟨x.a,x.b/8,x.d/8,x.c/8⟩

theorem chart_dynamics (s : Bool) (x : V) :
    chart (step s x) = modes s (chart x) := by
  cases s <;> ext <;> simp [chart,step,modes,row,dot] <;> ring

def run (s : Bool) : Nat → V → V
  | 0, x => x
  | n+1, x => step s (run s n x)

def coarse (x : V) : ℝ × ℝ := ((chart x).a,(chart x).b)
def fine (x : V) : ℝ × ℝ × ℝ := ((chart x).a,(chart x).b,(chart x).c)

theorem coarse_all_times (n : Nat) (x : V) :
    coarse (run false n x) = coarse (run true n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ha := congrArg Prod.fst ih
    have hb := congrArg Prod.snd ih
    change (chart (run false n x)).a = (chart (run true n x)).a at ha
    change (chart (run false n x)).b = (chart (run true n x)).b at hb
    simp only [coarse,run,chart_dynamics,modes,ha,hb]

/-- The non-swapping chain's fine transcript retains exactly three independent
coordinates. The fourth is invisible, including on arbitrary input states. -/
theorem nonswap_fine_fibers (x y : V) :
    (∀ n, fine (run false n x) = fine (run false n y)) ↔ fine x = fine y := by
  constructor
  · intro h; exact h 0
  · intro h n
    induction n with
    | zero => exact h
    | succ n ih =>
      have ha := congrArg (fun z : ℝ × ℝ × ℝ => z.1) ih
      have hb := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) ih
      have hc := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) ih
      change (chart (run false n x)).a = (chart (run false n y)).a at ha
      change (chart (run false n x)).b = (chart (run false n y)).b at hb
      change (chart (run false n x)).c = (chart (run false n y)).c at hc
      simp only [fine,run,chart_dynamics,modes,ha,hb,hc]

/-- At the finer scale the swapping chain separates even the fourth
coordinate using only the initial readout and one more tick. -/
theorem swap_two_reads (x y : V) :
    fine x = fine y ∧ fine (step true x) = fine (step true y) ↔ x = y := by
  constructor
  · rintro ⟨h,g⟩
    have ha := congrArg (fun z : ℝ × ℝ × ℝ => z.1) h
    have hb := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h
    have hc := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h
    have hd := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) g
    change (chart x).a = (chart y).a at ha
    change (chart x).b = (chart y).b at hb
    change (chart x).c = (chart y).c at hc
    change (chart (step true x)).c = (chart (step true y)).c at hd
    simp only [chart_dynamics,modes] at hd
    have eqm : chart x = chart y := V.ext _ _ ha hb hc (by linarith)
    simpa only [chart_inverse] using congrArg chart eqm
  · rintro rfl; exact ⟨rfl,rfl⟩

theorem swap_fine_fibers (x y : V) :
    (∀ n, fine (run true n x) = fine (run true n y)) ↔ x = y := by
  constructor
  · intro h
    exact (swap_two_reads x y).1 ⟨h 0,h 1⟩
  · rintro rfl n; rfl

theorem independent_hidden_coordinate (a b c d : ℝ) :
    ∃ x : V, fine x = (a,b,c) ∧ (chart x).d = d := by
  refine ⟨chart ⟨a,b,c,d⟩, ?_⟩
  simp only [fine,chart_inverse,and_self]

end
end GSD26.ScaleExpansion
