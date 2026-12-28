import Init.Data.Bool
import Init.Data.List.Lemmas

namespace CSC22.RetentionObservables

abbrev Pair := Bool × Bool
/-- The hidden pair obeys the one full equation x+y=0 over the two-element field. -/
def Full (p : Pair) : Prop := xor p.1 p.2 = false
/-- Removing that only receipt leaves the empty system of equations. -/
def Retained (_ : Pair) : Prop := True

inductive Coordinate | x | y

def observe : Coordinate → Pair → Bool
  | .x, p => p.1
  | .y, p => p.2

def projection (eligible : Pair → Prop) (i : Coordinate) (b : Bool) : Prop :=
  ∃ p, eligible p ∧ observe i p = b

def joint (eligible : Pair → Prop) (x y : Bool) : Prop :=
  ∃ p, eligible p ∧ observe .x p = x ∧ observe .y p = y

/-- Both values of either individual coordinate remain possible under each ledger. -/
theorem both_marginals_full (i : Coordinate) (b : Bool) :
    projection Full i b ∧ projection Retained i b := by
  have hd : Full (b,b) := by cases b <;> rfl
  have obs : observe i (b,b) = b := by cases i <;> rfl
  exact ⟨⟨(b,b),hd,obs⟩,⟨(b,b),True.intro,obs⟩⟩

/-- All and only the two diagonal joint outcomes satisfy the full ledger;
    all four joint outcomes satisfy the retained ledger. -/
theorem joint_outcomes_exact (x y : Bool) :
    (joint Full x y ↔ x = y) ∧ joint Retained x y := by
  constructor
  · constructor
    · rintro ⟨⟨a,b⟩,h,ha,hb⟩
      change a = x at ha
      change b = y at hb
      subst x; subst y
      cases a <;> cases b <;> simp_all [Full]
    · intro eq; subst y
      exact ⟨(x,x), by cases x <;> rfl, rfl, rfl⟩
  · exact ⟨(x,y),True.intro,rfl,rfl⟩

/-- Knowing every named coordinate's possible votes does not determine
    the set of possible joint votes, already with just two coordinates. -/
theorem named_equal_joint_unequal :
    (∀ i b, projection Full i b ↔ projection Retained i b) ∧
    ¬ (∀ x y, joint Full x y ↔ joint Retained x y) := by
  constructor
  · intro i b
    obtain ⟨hfull,hret⟩ := both_marginals_full i b
    exact ⟨fun _ => hret, fun _ => hfull⟩
  · intro eq
    obtain ⟨fullDiag,ret⟩ := joint_outcomes_exact false true
    have h := fullDiag.mp ((eq false true).mpr ret)
    contradiction

/-- Three distinct IDs with identical payload x=1. The retention policy
    stores first and second only. -/
inductive Receipt | first | second | third
inductive Deletion | onlyFirst | onlySecond | both

def kept : Receipt → Prop
  | .first | .second => True
  | .third => False

def survives : Deletion → Receipt → Prop
  | .onlyFirst, .first | .onlySecond, .second => False
  | .both, .first | .both, .second => False
  | _, _ => True

def feasible (scenario : Deletion) (stored : Receipt → Prop) (x : Bool) : Prop :=
  ∀ i, stored i → survives scenario i → x = true

def allIDs (_ : Receipt) : Prop := True

/-- The full ledger still forces true under either single deletion or both;
    each single deletion preserves that full feasible set using retained IDs. -/
theorem individual_deletions_preserve (x : Bool) :
    (∀ s, feasible s allIDs x ↔ x = true) ∧
    (feasible .onlyFirst kept x ↔ feasible .onlyFirst allIDs x) ∧
    (feasible .onlySecond kept x ↔ feasible .onlySecond allIDs x) := by
  have full : ∀ s, feasible s allIDs x ↔ x = true := by
    intro s
    exact ⟨fun h => h .third True.intro (by cases s <;> trivial),
           fun hx _ _ _ => hx⟩
  refine ⟨full, ?_, ?_⟩
  · exact ⟨fun h => (full _).mpr (h .second True.intro True.intro),
           fun h _ _ _ => (full _).mp h⟩
  · exact ⟨fun h => (full _).mpr (h .first True.intro True.intro),
           fun h _ _ _ => (full _).mp h⟩

/-- Composing the deletions makes either retained vote possible, even though
    the full ledger still forces true using its remaining third receipt. -/
theorem joint_deletion_fails :
    (∀ b, feasible .both kept b) ∧ ¬ feasible .both allIDs false := by
  constructor
  · intro b i stored alive
    cases i with
    | first | second => exact False.elim alive
    | third => exact False.elim stored
  · intro h
    have bad := h .third True.intro True.intro
    contradiction

end CSC22.RetentionObservables
