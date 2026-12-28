import CalibratedPairGate
import FiniteTailDominance

namespace GSD.Batch52.WeightedMarginBridge
open GSD.Batch50.CalibratedPairGate
variable {K : Type*} [LinearOrderedField K]

def bitRatio (r : K) (x y : Bool) : K :=
  if x = y then 1 else if x then r⁻¹ else r

theorem low_high_ratio (s p : K) (hs : 0 < s) (hp : 1 < p) :
    low s (1/(2*p-1)) / high s (1/(2*p-1)) = 1-1/p := by
  have hd : 0 < 2*p-1 := by linarith
  have hn : 0 < 1 + 1/(2*p-1) := by linarith [div_pos (show (0:K)<1 by norm_num) hd]
  apply (div_eq_iff (ne_of_gt (mul_pos hs hn))).2
  change s*(1 - 1/(2*p-1)) = (1 - 1/p) * (s*(1 + 1/(2*p-1)))
  have hp0 : p ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hd,hp0]
  ring

theorem normalized_pair (l h r : K) (hl : 0 < l) (hh : 0 < h)
    (hr : l/h = r) (x y : Bool) :
    pairWeight l h x y / (l*h) = bitRatio r x y := by
  have hl0 := ne_of_gt hl
  have hh0 := ne_of_gt hh
  rw [← hr]
  cases x <;> cases y <;> simp [pairWeight,bitRatio,hl0,hh0] <;>
    field_simp [hl0,hh0] <;> ring

theorem reciprocal_envelope (r : K) (hr : 0 < r) (hr1 : r ≤ 1) (x y : Bool) :
    r ≤ bitRatio r x y ∧ r ≤ (bitRatio r x y)⁻¹ := by
  have ho : 1 ≤ r⁻¹ := by
    rw [← one_div]
    exact (le_div_iff hr).2 (by simpa using hr1)
  cases x <;> cases y <;> simp [bitRatio,hr1,hr1.trans ho]

def ratios : List (Tick K) → List K
  | [] => []
  | ((l,h),(x,y)) :: ts => pairWeight l h x y / (l*h) :: ratios ts

theorem normalized_product (ts : List (Tick K))
    (hn : ∀ t ∈ ts, t.1.1*t.1.2 ≠ 0) :
    score ts = baseline ts * (ratios ts).prod := by
  induction ts with
  | nil => simp [score,baseline,ratios]
  | cons t ts ih =>
    rcases t with ⟨⟨l,h⟩,⟨x,y⟩⟩
    have hh := hn ((l,h),(x,y)) (List.mem_cons_self _ _)
    have ht := ih (fun u hu => hn u (List.mem_cons_of_mem _ hu))
    simp only [score,baseline,ratios,List.prod_cons]
    rw [ht]
    field_simp [hh]
    ring

theorem margin_implies_step (l h a b r : K) (hh : 0 < h) (hb : 0 < b)
    (hr : l/h = r) (win : r < a/b) (lose : (a/b)*r < 1) :
    l*b < h*a ∧ l*a < h*b := by
  have he : l = r*h := (div_eq_iff (ne_of_gt hh)).mp hr
  constructor
  · have hw := (lt_div_iff hb).mp win
    rw [he]
    calc
      r*h*b = h*(r*b) := by ring
      _ < h*a := mul_lt_mul_of_pos_left hw hh
  · have hdiv : a*r/b < 1 := by simpa only [div_mul_eq_mul_div₀] using lose
    have hw : a*r < b := by simpa only [one_mul] using (div_lt_iff hb).mp hdiv
    rw [he]
    calc
      r*h*a = h*(a*r) := by ring
      _ < h*b := mul_lt_mul_of_pos_left hw hh

theorem tail_bound_implies_step (xs : List (K × K)) (e l h a b : K)
    (he : e < 1) (hh : 0 < h) (hb : 0 < b)
    (hhead : l/h = 1-e)
    (ha : a/b = GSD.Batch51.FiniteTailDominance.score xs)
    (hs : GSD.Batch51.FiniteTailDominance.deficit xs < e)
    (hx : ∀ x ∈ xs, 0 ≤ x.1 ∧ x.1 < 1 ∧ 1-x.1 ≤ x.2 ∧ 1-x.1 ≤ x.2⁻¹) :
    l*b < h*a ∧ l*a < h*b := by
  have hm := GSD.Batch51.FiniteTailDominance.strict_tail_margin xs e he hs hx
  apply margin_implies_step l h a b (1-e) hh hb hhead
  · rw [ha]; exact hm.1
  · rw [ha]; exact hm.2

#print axioms low_high_ratio
#print axioms normalized_pair
#print axioms reciprocal_envelope
#print axioms normalized_product
#print axioms margin_implies_step
#print axioms tail_bound_implies_step

end GSD.Batch52.WeightedMarginBridge
