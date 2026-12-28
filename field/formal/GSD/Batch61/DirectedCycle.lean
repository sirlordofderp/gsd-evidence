import Mathlib.Tactic
namespace Review.Cycle
noncomputable section
abbrev State := ℝ × ℝ × ℝ
def L (r : ℝ) (x : State) : State :=
  (r*(x.1-x.2.1),r*(x.2.1-x.2.2),r*(x.2.2-x.1))
def invL (r : ℝ) (x : State) : State :=
  ((x.1-x.2.2)/(3*r),(x.2.1-x.1)/(3*r),(x.2.2-x.2.1)/(3*r))
def skew (r : ℝ) (x : State) : State :=
  (r*(x.2.2-x.2.1)/2,r*(x.1-x.2.2)/2,r*(x.2.1-x.1)/2)
def dot (x y : State) := (x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2)/3
def centered (x : State) := x.1+x.2.1+x.2.2=0

theorem stationary (r : ℝ) (x : State) (a : ℝ) :
    centered (L r x) ∧ L r (a,a,a) = (0,0,0) ∧ centered (invL r x) := by
  simp only [centered,L,invL,Prod.mk.injEq]
  constructor
  · ring
  exact ⟨by simp,by ring⟩

theorem inverse (r : ℝ) (hr : 0 < r) (x : State) (h : centered x) :
    L r (invL r x) = x ∧ invL r (L r x) = x := by
  obtain ⟨a,b,c⟩ := x
  simp only [centered] at h
  have e : c = -a-b := by linarith
  subst c
  simp only [invL,L,Prod.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> field_simp <;> ring

theorem decomposition (r : ℝ) (x y : State) (h : centered x) :
    dot (skew r x) y = -dot x (skew r y) ∧
    L r x = (3*r/2) • x + skew r x ∧
    skew r (skew r x) = (-(3*r^2)/4) • x := by
  obtain ⟨a,b,c⟩ := x
  simp only [centered] at h
  have e : c = -a-b := by linarith
  subst c
  refine ⟨?_,?_,?_⟩
  · unfold dot skew
    ring
  · ext <;> simp [L,skew] <;> ring
  · ext <;> simp [skew] <;> ring

theorem all_markers (r : ℝ) (hr : 0 < r) (x : State) (h : centered x)
    (unit : dot x x = 1) :
    dot x (L r x) = 3*r/2 ∧ dot x (invL r x) = 1/(2*r) ∧
    dot x (invL r x) < 1 / dot x (L r x) := by
  obtain ⟨a,b,c⟩ := x
  simp only [centered] at h
  have e : c = -a-b := by linarith
  subst c
  simp only [dot] at unit
  have p : dot (a,b,-a-b) (L r (a,b,-a-b)) = 3*r/2 := by
    simp only [dot,L]
    linarith only [congrArg (fun z => r*z) unit]
  have q : dot (a,b,-a-b) (invL r (a,b,-a-b)) = 1/(2*r) := by
    simp only [dot,invL]
    field_simp
    linarith only [congrArg (fun z => r*z) unit]
  rw [p,q]
  exact ⟨rfl,rfl,one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

#print axioms stationary
#print axioms inverse
#print axioms decomposition
#print axioms all_markers
end
end Review.Cycle
