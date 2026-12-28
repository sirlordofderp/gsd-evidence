import Lean

namespace GSD.B02.IntervalTravel
-- Exact ordered integer coordinates. All coordinates on any fixed rational
-- grid reduce to this by scaling; the formal instance below is Int only.
structure Interval where
  lo : Int
  hi : Int
  valid : lo ≤ hi

def Inside (i : Interval) (x : Int) := i.lo ≤ x ∧ x ≤ i.hi

def clamp (i : Interval) (x : Int) : Int :=
  if x < i.lo then i.lo else if i.hi < x then i.hi else x

def dist (x y : Int) : Int := if x ≤ y then y - x else x - y

theorem clamp_inside (i : Interval) (x : Int) : Inside i (clamp i x) := by
  unfold Inside clamp
  have h := i.valid
  split <;> (try split) <;> constructor <;> omega

theorem dist_triangle (x y z : Int) : dist x z ≤ dist x y + dist y z := by
  simp only [dist]
  split <;> split <;> split <;> omega

theorem dist_nonnegative (x y : Int) : 0 ≤ dist x y := by
  unfold dist; split <;> omega

theorem clamp_gate (i : Interval) (x y : Int) (hy : Inside i y) :
  dist x (clamp i x) + dist (clamp i x) y = dist x y := by
  obtain ⟨a,b⟩ := hy
  unfold clamp
  repeat' first | split | unfold dist | omega

-- An arbitrary comparator specifies its own feasible endpoint per interval.
structure Visit where
  I : Interval
  y : Int
  feasible : Inside I y

def greedyCost : List Visit → Int → Int
  | [], _ => 0
  | v::vs, x => dist x (clamp v.I x) + greedyCost vs (clamp v.I x)

def rivalCost : List Visit → Int → Int
  | [], _ => 0
  | v::vs, y => dist y v.y + rivalCost vs v.y

def lastGreedy : List Visit → Int → Int
  | [], x => x
  | v::vs, x => lastGreedy vs (clamp v.I x)

def lastRival : List Visit → Int → Int
  | [], y => y
  | v::vs, _ => lastRival vs v.y

theorem travel_with_discrepancy (vs : List Visit) (x y : Int) :
  greedyCost vs x + dist (lastGreedy vs x) (lastRival vs y)
   ≤ dist x y + rivalCost vs y := by
  induction vs generalizing x y with
  | nil => simp [greedyCost,rivalCost,lastGreedy,lastRival]
  | cons v vs ih =>
    have step := clamp_gate v.I x v.y v.feasible
    have tri := dist_triangle x y v.y
    have rest := ih (clamp v.I x) v.y
    simp only [greedyCost, rivalCost, lastGreedy, lastRival]
    omega

theorem greedy_prefix_optimal (vs : List Visit) (x : Int) :
  greedyCost vs x ≤ rivalCost vs x := by
  have hp := travel_with_discrepancy vs x x
  have hn := dist_nonnegative (lastGreedy vs x) (lastRival vs x)
  have hz : dist x x = 0 := by simp [dist]
  omega

theorem over_cap_impossible (vs : List Visit) (x cap : Int)
  (h : cap < greedyCost vs x) : cap < rivalCost vs x := by
  have := greedy_prefix_optimal vs x
  omega

end GSD.B02.IntervalTravel
