import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GSD24.DiagonalScopes

def sign : Bool → ℝ | false => 1 | true => -1

/-- For a freely varying binary pair, both sign singletons are needed
in the linear span: no nonzero linear relation holds. -/
theorem free_singletons (a b : ℝ)
    (h : ∀ x y : Bool, a * sign x + b * sign y = 0) : a=0 ∧ b=0 := by
  have h0 := h false false
  have h1 := h false true
  simp [sign] at h0 h1
  constructor <;> linarith

/-- Parameterize the diagonal by its common sign. The two singletons now
span one, not two, directions: exact criterion for a linear relation. -/
theorem diagonal_relation (a b : ℝ) :
    (∀ t : Bool, a * sign t + b * sign t = 0) ↔ a+b=0 := by
  constructor
  · intro h
    simpa [sign] using h false
  · intro h t
    rw [← add_mul, h, zero_mul]

theorem diagonal_joint_constant : (∀ t : Bool, sign t * sign t = 1) ∧ sign false ≠ sign true := by
  constructor
  · intro t; cases t <;> simp [sign]
  · norm_num [sign]

/-- Three points and the cyclic shift on them. The centered seed observable
is the vector (1,-1,0); its cyclic shifts are p0,p1,p2. -/
inductive Site where | x | y | z
  deriving DecidableEq

def rot : Site → Site | .x => .y | .y => .z | .z => .x
def p0 : Site → ℝ | .x => 1 | .y => -1 | .z => 0
def p1 (i : Site) := p0 (rot i)
def p2 (i : Site) := p1 (rot i)

def shift (f : Site → Site → ℝ) : Site → Site → ℝ := fun i j => f (rot i) (rot j)
def prodObs (f g : Site → ℝ) : Site → Site → ℝ := fun i j => f i * g j

private theorem period3 (i : Site) : rot (rot (rot i)) = i := by cases i <;> rfl

/-- The synchronous orbit stays within three specified products at all
word lengths, so its real linear span has at most three generators. -/
theorem synchronous_menu (n : ℕ) :
    (shift^[n]) (prodObs p0 p0) = prodObs p0 p0 ∨
    (shift^[n]) (prodObs p0 p0) = prodObs p1 p1 ∨
    (shift^[n]) (prodObs p0 p0) = prodObs p2 p2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h|h
    · exact Or.inr (Or.inl (congrArg shift h))
    · exact Or.inr (Or.inr (congrArg shift h))
    · left
      rw [h]
      funext i j
      simp only [shift,prodObs,p2,p1,period3]

/-- The two local factors span all three shifted observations. -/
theorem third_factor (i : Site) : p2 i = -(p0 i + p1 i) := by
  cases i <;> norm_num [p0,p1,p2,rot]

/-- Four independently shifted products have no real linear relation.
Together with the previous theorem this verifies the 3-vs-4 obstruction
without relying on numerical matrix rank. -/
theorem four_independent_products (a b c d : ℝ)
    (h : ∀ i j : Site, a * prodObs p0 p0 i j + b * prodObs p0 p1 i j +
      c * prodObs p1 p0 i j + d * prodObs p1 p1 i j = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have h11 := h .y .y
  have h12 := h .y .z
  have h21 := h .z .y
  have h22 := h .z .z
  simp [prodObs,p0,p1,rot] at h11 h12 h21 h22
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end GSD24.DiagonalScopes
