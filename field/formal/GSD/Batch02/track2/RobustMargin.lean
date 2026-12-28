import Lean

namespace GSD.B02.RobustMargin

-- One uncertainty state for both scores, not two independent draws.
-- Bound is on the rival-minus-candidate perturbation.
theorem attained_support_guard {State Rival V : Type} [LT V] [LE V]
  (lt_of_le_of_lt : ∀ {a b c : V}, a ≤ b → b < c → a < c)
  (licensed : State → Prop) (gap support : Rival → V) (loss : Rival → State → V)
  (bound : ∀ j u, licensed u → loss j u ≤ support j)
  (attain : ∀ j, ∃ u, licensed u ∧ loss j u = support j) :
  (∀ u, licensed u → ∀ j, loss j u < gap j) ↔ (∀ j, support j < gap j) := by
  constructor
  · intro h j
    obtain ⟨u,hu,he⟩ := attain j
    rw [← he]
    exact h u hu j
  · intro h u hu j
    exact lt_of_le_of_lt (bound j u hu) (h j)

-- Exact integer box instance. Axis coefficient is the signed difference of
-- score sensitivities, so common disturbances cancel before this stage.
structure Axis where
  a : Int
  r : Int
  hr : 0 ≤ r

def corner (q : Axis) := if 0 ≤ q.a then -q.r else q.r
def magnitude (a : Int) := if 0 ≤ a then a else -a

theorem corner_licensed (q : Axis) : -q.r ≤ corner q ∧ corner q ≤ q.r := by
  have := q.hr
  unfold corner
  split <;> constructor <;> omega

theorem corner_value (q : Axis) :
  q.a * corner q = -(magnitude q.a * q.r) := by
  unfold corner magnitude
  split <;> simp_all [Int.mul_neg,Int.neg_mul]

theorem corner_le (q : Axis) (z : Int) (lo : -q.r ≤ z) (hi : z ≤ q.r) :
  q.a * corner q ≤ q.a * z := by
  unfold corner
  split
  next h => exact Int.mul_le_mul_of_nonneg_left lo h
  next h => exact Int.mul_le_mul_of_nonpos_left (by omega) hi

inductive Value : List Axis → Int → Prop
  | nil : Value [] 0
  | cons {qs : List Axis} {v : Int} (q : Axis) (z : Int)
      (lo : -q.r ≤ z) (hi : z ≤ q.r) (rest : Value qs v) :
      Value (q::qs) (q.a*z + v)

def supportCost : List Axis → Int
  | [] => 0
  | q::qs => magnitude q.a * q.r + supportCost qs

theorem lower_bound {qs : List Axis} {v : Int} (hv : Value qs v) :
  -supportCost qs ≤ v := by
  induction hv with
  | nil => decide
  | cons q z lo hi _ ih =>
    have step := corner_le q z lo hi
    rw [corner_value] at step
    simp only [supportCost]
    omega

theorem corner_attains (qs : List Axis) : Value qs (-supportCost qs) := by
  induction qs with
  | nil => exact Value.nil
  | cons q qs ih =>
    have h := corner_licensed q
    have w := Value.cons q (corner q) h.1 h.2 ih
    rw [corner_value] at w
    simpa only [supportCost,Int.neg_add,Int.add_comm] using w

theorem exact_positive_guard (qs : List Axis) (nominal : Int) :
  (∀ v, Value qs v → 0 < nominal + v) ↔ supportCost qs < nominal := by
  constructor
  · intro h
    have := h _ (corner_attains qs)
    omega
  · intro h v hv
    have := lower_bound hv
    omega

end GSD.B02.RobustMargin
