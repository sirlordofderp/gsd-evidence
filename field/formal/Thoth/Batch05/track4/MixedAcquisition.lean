import Lean

namespace CSC05.Mixed

inductive State where | zero | one | two
  deriving DecidableEq

open State

def a (x : State) : State → State
  | zero => one
  | one => one
  | two => x

def b (y : State) : State → State
  | zero => two
  | one => y
  | two => two

/-- n repetitions of precisely one independently available action. -/
def repeatArm (f : State → State) (s : State) : Nat → State
  | 0 => s
  | n+1 => f (repeatArm f s n)

theorem pureA (x : State) (n : Nat) : repeatArm (a x) zero (n+1) = one := by
  induction n with
  | zero => rfl
  | succ _ ih => change a x _ = one; rw [ih]; rfl

theorem pureB (y : State) (n : Nat) : repeatArm (b y) zero (n+1) = two := by
  induction n with
  | zero => rfl
  | succ _ ih => change b y _ = two; rw [ih]; rfl

theorem pure_indistinguishable (x y u v : State) (n : Nat) :
    repeatArm (a x) zero n = repeatArm (a u) zero n ∧
    repeatArm (b y) zero n = repeatArm (b v) zero n := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n => exact ⟨(pureA x n).trans (pureA u n).symm,
                     (pureB y n).trans (pureB v n).symm⟩

theorem mixed_reveals (x y : State) :
    b y (a x zero) = y ∧ a x (b y zero) = x := ⟨rfl,rfl⟩

/-- After supervised AB=0, ABA is forced but every BA outcome remains possible. -/
theorem teachAB0_predictABA (x y : State) (h : b y (a x zero) = zero) :
    a x (b y (a x zero)) = one := by rw [h]; rfl

theorem anyBA_afterAB0 (desired : State) :
    ∃ x y : State, b y (a x zero) = zero ∧ a x (b y zero) = desired :=
  ⟨desired, zero, rfl, rfl⟩

theorem commutes_iff (x y : State) :
    (∀ s, a x (b y s) = b y (a x s)) ↔
    ((x = one ∧ y = one) ∨ (x = two ∧ y = two)) := by
  have rows (P : State → Prop) : (∀ s, P s) ↔ P zero ∧ P one ∧ P two := by
    constructor
    · intro h; exact ⟨h zero,h one,h two⟩
    · rintro ⟨h0,h1,h2⟩ s; cases s <;> assumption
  rw [rows]
  cases x <;> cases y <;> decide

end CSC05.Mixed
