import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace GSD.Batch50.CalibratedPairGate
variable {K : Type*} [LinearOrderedField K]

def low (s d : K) : K := s * (1-d)
def high (s d : K) : K := s * (1+d)

theorem fair_prior (s d : K) : (low s d + high s d)/2 = s := by
  unfold low high
  ring

theorem affine_window (a d : K) (ha1 : a ≤ 1)
    (hd : 0 ≤ d) (hda : d ≤ a) :
    1-2*a ≤ low (1-a) d ∧ low (1-a) d ≤ high (1-a) d ∧ high (1-a) d ≤ 1 := by
  have h0 : 0 ≤ 1-a := sub_nonneg.mpr ha1
  have h1 := mul_le_mul_of_nonneg_left (show 1-a ≤ 1-d by linarith) h0
  have h2 := mul_le_mul_of_nonneg_left (show 1-d ≤ 1+d by linarith) h0
  unfold low high
  constructor
  · nlinarith [sq_nonneg a]
  constructor
  · exact h2
  · nlinarith [sq_nonneg a]

theorem high_low_ratio (s p : K) (hs : 0 < s) (hp : 1 < p) :
    high s (1/(2*p-1)) / low s (1/(2*p-1)) = p/(p-1) := by
  have hden : 0 < 2*p-1 := by linarith
  have hden0 : 2*p-1 ≠ 0 := ne_of_gt hden
  have hp0 : p-1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hf : 0 < 1 - 1/(2*p-1) := by
    apply sub_pos.mpr
    apply (div_lt_iff hden).2
    linarith
  have hl : 0 < low s (1/(2*p-1)) := mul_pos hs hf
  have hl0 := ne_of_gt hl
  apply (div_eq_iff hl0).2
  unfold high low
  field_simp [hden0, hp0]
  ring

def pairWeight (l h : K) (x y : Bool) : K :=
  (if x then h else l) * (if y then l else h)

theorem matched_baseline (l h : K) (x : Bool) :
    pairWeight l h x x = l*h := by
  cases x <;> simp [pairWeight, mul_comm]

theorem dominant_step (l h a b : K) (hl : 0 < l) (hh : 0 < h)
    (win : l*b < h*a) (lose : l*a < h*b) (x y : Bool) :
    decide (l*h*b ≤ pairWeight l h x y * a) =
      if x = y then decide (b ≤ a) else x := by
  cases x <;> cases y
  · simpa [pairWeight] using
      (show decide (l*h*b ≤ l*h*a) = decide (b ≤ a) by
         simp [mul_le_mul_left (mul_pos hl hh)])
  · change decide (l*h*b ≤ l*l*a) = false
    apply decide_eq_false
    apply not_le_of_gt
    calc
      l*l*a = l*(l*a) := by ring
      _ < l*(h*b) := mul_lt_mul_of_pos_left lose hl
      _ = l*h*b := by ring
  · change decide (l*h*b ≤ h*h*a) = true
    apply decide_eq_true
    apply le_of_lt
    calc
      l*h*b = h*(l*b) := by ring
      _ < h*(h*a) := mul_lt_mul_of_pos_left win hh
      _ = h*h*a := by ring
  · simpa [pairWeight, mul_comm h l] using
      (show decide (l*h*b ≤ l*h*a) = decide (b ≤ a) by
         simp [mul_le_mul_left (mul_pos hl hh)])

abbrev Tick (K : Type*) := (K × K) × (Bool × Bool)

def score : List (Tick K) → K
  | [] => 1
  | ((l,h),(x,y)) :: ts => pairWeight l h x y * score ts

def baseline : List (Tick K) → K
  | [] => 1
  | ((l,h),_) :: ts => l*h*baseline ts

def lex : List (Tick K) → Bool
  | [] => true
  | (_,(x,y)) :: ts => if x = y then lex ts else x

def dominant : List (Tick K) → Prop
  | [] => True
  | ((l,h),_) :: ts => 0 < l ∧ 0 < h ∧
      l * baseline ts < h * score ts ∧ l * score ts < h * baseline ts ∧ dominant ts

theorem conditional_gate (ts : List (Tick K)) (h : dominant ts) :
    decide (baseline ts ≤ score ts) = lex ts := by
  induction ts with
  | nil => simp [score, baseline, lex]
  | cons t ts ih =>
    rcases t with ⟨⟨l,hg⟩,⟨x,y⟩⟩
    rcases h with ⟨hl,hh,win,lose,ht⟩
    change decide (l*hg*baseline ts ≤ pairWeight l hg x y*score ts) =
      (if x = y then lex ts else x)
    rw [dominant_step l hg (score ts) (baseline ts) hl hh win lose x y, ih ht]

#print axioms fair_prior
#print axioms affine_window
#print axioms high_low_ratio
#print axioms matched_baseline
#print axioms dominant_step
#print axioms conditional_gate

end GSD.Batch50.CalibratedPairGate
