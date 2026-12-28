import Std

/- GSD CSC-001 C037 D2, Trevor and Dots.
Independent reconstruction of the three languages, not the learning process. -/
namespace UCFH.Observation

variable {X Y A B : Type}

def run (step : X → A → X) (s : X) : List A → X
  | [] => s
  | a :: w => run step (step s a) w

/-- A closed relation with equal readouts certifies all finite words. -/
theorem closed (f : X → A → X) (g : Y → A → Y) (p : X → B) (q : Y → B)
    (rel : X → Y → Prop)
    (step : ∀ x y, rel x y → ∀ a, rel (f x a) (g y a))
    (read : ∀ x y, rel x y → p x = q y)
    (x : X) (y : Y) (start : rel x y) (w : List A) :
    p (run f x w) = q (run g y w) := by
  induction w generalizing x y with
  | nil => exact read _ _ start
  | cons a w ih => exact ih _ _ (step _ _ start a)

inductive Dict where
  | zeroTen
  | allPairs
  | zeroTenEleven

def unitWord : Dict → Bool → Bool
  | .allPairs, _ => false
  | _, b => !b

def pairWord : Dict → Bool → Bool → Bool
  | .zeroTen, a, b => a && !b
  | .allPairs, _, _ => true
  | .zeroTenEleven, a, _ => a

/-- Try every legal initial token, including both possible token lengths. -/
def parse (d : Dict) : List Bool → Bool
  | [] => true
  | [a] => unitWord d a
  | a :: b :: w => (unitWord d a && parse d (b :: w)) ||
      (pairWord d a b && parse d w)

inductive State where
  | ready
  | pending
  | dead

def next (d : Dict) : State → Bool → State
  | .dead, _ => .dead
  | .ready, b => match d with
    | .allPairs => .pending
    | _ => if b then .pending else .ready
  | .pending, b => match d with
    | .zeroTen => if b then .dead else .ready
    | _ => .ready

def accept : State → Bool
  | .ready => true
  | _ => false

theorem dead (d : Dict) (w : List Bool) : run (next d) .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Word break and one deterministic transition table per dictionary
agree for every input length, including empty and incomplete words. -/
theorem equivalent (d : Dict) (w : List Bool) :
    parse d w = accept (run (next d) .ready w) := by
  induction w using parse.induct with
  | case1 => rfl
  | case2 a => cases d <;> cases a <;> rfl
  | case3 a b w h1 h2 =>
    rw [parse, h1, h2]
    cases d <;> cases a <;> cases b <;>
      simp [unitWord,pairWord,run,next,dead,accept]

end UCFH.Observation
