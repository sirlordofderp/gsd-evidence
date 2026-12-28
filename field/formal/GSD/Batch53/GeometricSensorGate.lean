import WeightedMarginBridge

namespace GSD.Batch53.GeometricSensorGate
open GSD.Batch50.CalibratedPairGate GSD.Batch52.WeightedMarginBridge
abbrev TailScore {K : Type*} [LinearOrderedField K] := @GSD.Batch51.FiniteTailDominance.score K _
variable {K : Type*} [LinearOrderedField K]

def ticks (s : K) : K → List (Bool × Bool) → List (Tick K)
  | _, [] => []
  | p, xy :: xs =>
      ((low s (1/(2*p-1)), high s (1/(2*p-1))),xy) :: ticks s (4*p) xs

def factors : K → List (Bool × Bool) → List (K × K)
  | _, [] => []
  | p, (x,y) :: xs => (1/p,bitRatio (1-1/p) x y) :: factors (4*p) xs

private theorem next_pos (p : K) (hp : 1 < p) : 1 < 4*p := by linarith

private theorem positive (s p : K) (hs : 0 < s) (hp : 1 < p) :
    0 < low s (1/(2*p-1)) ∧ 0 < high s (1/(2*p-1)) := by
  have hd : 0 < 2*p-1 := by linarith
  have hlt : 1/(2*p-1) < 1 := (div_lt_iff hd).2 (by linarith)
  have hgt : 0 < 1/(2*p-1) := div_pos (by norm_num) hd
  exact ⟨mul_pos hs (by linarith),mul_pos hs (by linarith)⟩

theorem factors_geometric (p : K) (xs : List (Bool × Bool)) :
    (factors p xs).map Prod.fst =
      GSD.Batch51.FiniteTailDominance.geometric xs.length (1/p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    simp only [factors,List.map_cons,List.length_cons,GSD.Batch51.FiniteTailDominance.geometric]
    rw [ih]
    have he : 1/(4*p) = (1/p)/4 := by rw [div_div, mul_comm p]
    rw [he]

theorem factor_bounds (p : K) (hp : 1 < p) (xs : List (Bool × Bool)) :
    ∀ z ∈ factors p xs, 0 ≤ z.1 ∧ z.1 < 1 ∧ 1-z.1 ≤ z.2 ∧ 1-z.1 ≤ z.2⁻¹ := by
  induction xs generalizing p with
  | nil => simp [factors]
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    intro z hz
    simp only [factors,List.mem_cons] at hz
    rcases hz with rfl | hz
    · have h0 : 0 < 1/p := div_pos (by norm_num) (by linarith)
      have h1 : 1/p < 1 := (div_lt_iff (show 0 < p by linarith)).2 (by linarith)
      have h := reciprocal_envelope (1-1/p) (sub_pos.mpr h1) (by linarith) x y
      exact ⟨h0.le,h1,h⟩
    · exact ih (4*p) (next_pos p hp) z hz

theorem normalized_tail (s p : K) (hs : 0 < s) (hp : 1 < p) (xs : List (Bool × Bool)) :
    0 < baseline (ticks s p xs) ∧
    score (ticks s p xs) / baseline (ticks s p xs) = TailScore (factors p xs) := by
  induction xs generalizing p with
  | nil => simp [ticks,factors,baseline,score,TailScore,GSD.Batch51.FiniteTailDominance.score]
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    obtain ⟨hl,hh⟩ := positive s p hs hp
    obtain ⟨hb,he⟩ := ih (4*p) (next_pos p hp)
    have hr := low_high_ratio s p hs hp
    have hn := normalized_pair _ _ _ hl hh hr x y
    simp only [ticks,factors,baseline,score,TailScore,GSD.Batch51.FiniteTailDominance.score,List.map_cons,List.prod_cons]
    refine ⟨mul_pos (mul_pos hl hh) hb, ?_⟩
    rw [mul_div_mul_comm, hn, he]
    rfl

theorem all_positions_dominant (s p : K) (hs : 0 < s) (hp : 1 < p) (xs : List (Bool × Bool)) :
    dominant (ticks s p xs) := by
  induction xs generalizing p with
  | nil => trivial
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    obtain ⟨hl,hh⟩ := positive s p hs hp
    have hp' := next_pos p hp
    obtain ⟨hb,he⟩ := normalized_tail s (4*p) hs hp' xs
    have h0 : 0 < 1/p := div_pos (by norm_num) (by linarith)
    have h1 : 1/p < 1 := (div_lt_iff (show 0 < p by linarith)).2 (by linarith)
    have hg := factors_geometric (4*p) xs
    have er : 1/(4*p) = (1/p)/4 := by rw [div_div, mul_comm p]
    rw [er] at hg
    have hm := GSD.Batch51.FiniteTailDominance.geometric_strict_margin _ _ _ h0 h1 hg
      (factor_bounds (4*p) hp' xs)
    have hlocal := margin_implies_step _ _ _ _ _ hh hb (low_high_ratio s p hs hp)
      (by rw [he]; exact hm.1) (by rw [he]; exact hm.2)
    exact ⟨hl,hh,hlocal.1,hlocal.2,ih (4*p) hp'⟩

def inclusiveLex : List (Bool × Bool) → Bool
  | [] => true
  | (x,y) :: xs => if x=y then inclusiveLex xs else x

theorem tick_lex (s p : K) (xs : List (Bool × Bool)) : lex (ticks s p xs) = inclusiveLex xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    simp [ticks,lex,inclusiveLex,ih]

theorem geometric_gate (s p : K) (hs : 0 < s) (hp : 1 < p) (xs : List (Bool × Bool)) :
    decide (baseline (ticks s p xs) ≤ score (ticks s p xs)) = inclusiveLex xs :=
  (conditional_gate _ (all_positions_dominant s p hs hp xs)).trans (tick_lex s p xs)

#print axioms factors_geometric
#print axioms factor_bounds
#print axioms normalized_tail
#print axioms all_positions_dominant
#print axioms tick_lex
#print axioms geometric_gate
end GSD.Batch53.GeometricSensorGate
