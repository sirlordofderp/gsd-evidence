import AbsoluteScoreFloor

namespace GSD.Batch55.FiniteThresholdGap
open GSD.Batch50.CalibratedPairGate GSD.Batch53.GeometricSensorGate
variable {K : Type*} [LinearOrderedField K]

def rejectedCap (t seed : K) : List K → K
  | [] => seed
  | w :: ws => if w < t then max w (rejectedCap t seed ws) else rejectedCap t seed ws

theorem rejected_cap_spec (t seed : K) (hs : seed < t) (ws : List K) :
    rejectedCap t seed ws < t ∧
    ∀ w ∈ ws, w < t → w ≤ rejectedCap t seed ws := by
  induction ws with
  | nil => simp [rejectedCap,hs]
  | cons z zs ih =>
    by_cases hz : z < t
    · rw [rejectedCap, if_pos hz]
      refine ⟨max_lt hz ih.1, ?_⟩
      intro w hw ht
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact le_max_left _ _
      · exact (ih.2 w hmem ht).trans (le_max_right _ _)
    · rw [rejectedCap, if_neg hz]
      refine ⟨ih.1, ?_⟩
      intro w hw ht
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact (hz ht).elim
      · exact ih.2 w hmem ht

theorem finite_midpoint_cut (t : K) (ws : List K) :
    ∃ u < t, ∀ w ∈ ws, (t ≤ w ↔ u ≤ w) ∧ (t ≤ w ↔ u < w) := by
  let r := rejectedCap t (t-1) ws
  have h := rejected_cap_spec t (t-1) (by linarith) ws
  have hr : r < t := h.1
  let u := (r+t)/2
  have hu : u < t := by dsimp [u]; linarith
  have hru : r < u := by dsimp [u]; linarith
  refine ⟨u,hu,?_⟩
  intro w hw
  have he : u ≤ w → t ≤ w := by
    intro hle
    by_contra hc
    have rej : w ≤ r := h.2 w hw (lt_of_not_ge hc)
    exact (not_le_of_gt hru) (hle.trans rej)
  exact ⟨⟨fun ht => (hu.trans_le ht).le, he⟩,
    ⟨fun ht => hu.trans_le ht, fun ht => he ht.le⟩⟩

def readings : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | n+1 =>
    (((readings n).map (List.cons (false,false)) ++
    (readings n).map (List.cons (false,true))) ++
    (readings n).map (List.cons (true,false))) ++
    (readings n).map (List.cons (true,true))

theorem readings_complete (xs : List (Bool × Bool)) : xs ∈ readings xs.length := by
  induction xs with
  | nil => simp [readings]
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    cases x <;> cases y <;> simp only [List.length_cons,readings,List.mem_append] <;>
      first
      | exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨xs,ih,rfl⟩)))
      | exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨xs,ih,rfl⟩)))
      | exact Or.inl (Or.inr (List.mem_map.mpr ⟨xs,ih,rfl⟩))
      | exact Or.inr (List.mem_map.mpr ⟨xs,ih,rfl⟩)

theorem baseline_width (s p : K) (xs ys : List (Bool × Bool)) (h : xs.length = ys.length) :
    baseline (ticks s p xs) = baseline (ticks s p ys) := by
  induction xs generalizing p ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [ticks,baseline,ih (4*p) ys h]

theorem weighted_cut_stable (s p : K) (hs : 0 < s) (hp : 1 < p) (n : Nat) :
    ∃ u < baseline (ticks s p (List.replicate n (false,false))),
      ∀ xs : List (Bool × Bool), xs.length = n →
        decide (u < score (ticks s p xs)) = inclusiveLex xs := by
  let t := baseline (ticks s p (List.replicate n (false,false)))
  obtain ⟨u,hu,h⟩ := finite_midpoint_cut t ((readings n).map (fun xs => score (ticks s p xs)))
  refine ⟨u,hu,?_⟩
  intro xs hn
  have hm := readings_complete xs
  rw [hn] at hm
  have he : baseline (ticks s p xs) = t := baseline_width s p xs _ (by simpa using hn)
  have hf := (h _ (List.mem_map.mpr ⟨xs,hm,rfl⟩)).2
  have hg := geometric_gate s p hs hp xs
  rw [he] at hg
  rw [← hg]
  by_cases ht : t ≤ score (ticks s p xs)
  · simp [ht,hf.mp ht]
  · have hr : ¬u < score (ticks s p xs) := fun h' => ht (hf.mpr h')
    simp [ht,hr]

#print axioms rejected_cap_spec
#print axioms finite_midpoint_cut
#print axioms readings_complete
#print axioms baseline_width
#print axioms weighted_cut_stable
end GSD.Batch55.FiniteThresholdGap
