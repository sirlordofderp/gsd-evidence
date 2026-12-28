import GeometricSensorGate

namespace GSD.Batch54.AbsoluteScoreFloor
open GSD.Batch50.CalibratedPairGate GSD.Batch53.GeometricSensorGate
variable {K : Type*} [LinearOrderedField K]

theorem window (a p : K) (ha : a ≤ 1) (hp : 1 ≤ p) (hr : 1/p ≤ a) :
    1-2*a ≤ low (1-a) (1/(2*p-1)) ∧
    low (1-a) (1/(2*p-1)) ≤ high (1-a) (1/(2*p-1)) ∧
    high (1-a) (1/(2*p-1)) ≤ 1 := by
  have hden : 0 < 2*p-1 := by linarith
  apply affine_window a _ ha (div_nonneg (by norm_num) hden.le)
  exact (div_le_div_of_nonneg_left (by norm_num : (0:K) ≤ 1) (by linarith : 0<p)
    (by linarith : p ≤ 2*p-1)).trans hr

theorem pair_floor (a l h : K) (ha : a ≤ 1/4) (hl : 1-2*a ≤ l) (hlh : l≤h)
    (x y : Bool) : 1-4*a ≤ pairWeight l h x y ∧ 1-4*a ≤ l*h := by
  have h0 : 0 ≤ 1-2*a := by linarith
  have mulFloor : ∀ u v : K, 1-2*a ≤ u → 1-2*a ≤ v → 1-4*a ≤ u*v := by
    intro u v hu hv
    calc
      _ ≤ (1-2*a)*(1-2*a) := by nlinarith [sq_nonneg a]
      _ ≤ u*v := mul_le_mul hu hv h0 (h0.trans hu)
  refine ⟨?_, mulFloor l h hl (hl.trans hlh)⟩
  unfold pairWeight
  apply mulFloor
  · cases x <;> simp [hl,hl.trans hlh]
  · cases y <;> simp [hl,hl.trans hlh]

private theorem extend_floor (e n u v : K) (he : 0 ≤ e) (he1 : e ≤ 1) (hn : 0 ≤ n)
    (hu : 1-e ≤ u) (hv0 : 0 ≤ v) (hv : 1-e*n ≤ v) :
    0 ≤ u*v ∧ 1-e*(n+1) ≤ u*v := by
  have h0 : 0 ≤ 1-e := by linarith
  refine ⟨mul_nonneg (h0.trans hu) hv0, ?_⟩
  calc
    _ ≤ (1-e)*(1-e*n) := by nlinarith [mul_nonneg (mul_nonneg he he) hn]
    _ ≤ (1-e)*v := mul_le_mul_of_nonneg_left hv h0
    _ ≤ u*v := mul_le_mul_of_nonneg_right hu hv0

theorem finite_floor (a p : K) (ha0 : 0 ≤ a) (ha : a ≤ 1/4)
    (hp : 1 ≤ p) (hr : 1/p ≤ a) (xs : List (Bool × Bool)) :
    (0 ≤ score (ticks (1-a) p xs) ∧ 1-4*a*(xs.length : K) ≤ score (ticks (1-a) p xs)) ∧
    (0 ≤ baseline (ticks (1-a) p xs) ∧ 1-4*a*(xs.length : K) ≤ baseline (ticks (1-a) p xs)) := by
  induction xs generalizing p with
  | nil => norm_num [ticks, score, baseline]
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    have hp' : 1 ≤ 4*p := by linarith
    have hr' : 1/(4*p) ≤ a :=
      (div_le_div_of_nonneg_left (by norm_num : (0:K) ≤ 1) (by linarith : 0<p)
        (by linarith : p ≤ 4*p)).trans hr
    have ht := ih (4*p) hp' hr'
    have hw := window a p (by linarith) hp hr
    have hf := pair_floor a _ _ ha hw.1 hw.2.1 x y
    have he : 0 ≤ 4*a := by linarith
    have he1 : 4*a ≤ 1 := by linarith
    have hn : (0:K) ≤ xs.length := Nat.cast_nonneg _
    simpa only [ticks,score,baseline,List.length_cons,Nat.cast_succ] using
      And.intro (extend_floor _ _ _ _ he he1 hn hf.1 ht.1.1 ht.1.2)
        (extend_floor _ _ _ _ he he1 hn hf.2 ht.2.1 ht.2.2)

theorem archived_floor (xs : List (Bool × Bool)) (hk : 0 < xs.length) :
    let p : K := 8*(xs.length : K)
    let ts := ticks (1-1/p) p xs
    (1/2 : K) ≤ score ts ∧ (1/2 : K) ≤ baseline ts := by
  let n : K := xs.length
  have hn : (1 : K) ≤ n := by
    change (1:K) ≤ (xs.length : K)
    exact_mod_cast (Nat.succ_le_of_lt hk)
  have hn0 : 0 < n := by linarith
  have hp : 1 ≤ 8*n := by linarith
  have hp0 : 0 < 8*n := by linarith
  have ha : 1/(8*n) ≤ 1/4 := by apply (div_le_iff hp0).2; linarith
  have hm : (1:K)-4*(1/(8*n))*n = 1/2 := by
    field_simp [ne_of_gt hn0]
    <;> ring
  have h := finite_floor (1/(8*n)) (8*n) (div_nonneg (by norm_num) hp0.le) ha hp le_rfl xs
  change (1/2 : K) ≤ score (ticks (1-1/(8*n)) (8*n) xs) ∧
    (1/2 : K) ≤ baseline (ticks (1-1/(8*n)) (8*n) xs)
  rw [← hm]
  exact ⟨h.1.2,h.2.2⟩

#print axioms window
#print axioms pair_floor
#print axioms finite_floor
#print axioms archived_floor
end GSD.Batch54.AbsoluteScoreFloor
