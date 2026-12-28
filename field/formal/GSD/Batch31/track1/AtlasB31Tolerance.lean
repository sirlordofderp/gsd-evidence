import Mathlib.Tactic

namespace GSD31.Tolerance

/-- For a nonempty finite fiber of scalar readings, test the actual closed interval endpoints.
The largest lower endpoint is compared with the smallest upper endpoint. -/
theorem endpoints_iff_spread (s : Finset ℝ) (hs : s.Nonempty) (e : ℝ) :
    s.max' hs - e ≤ s.min' hs + e ↔ ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ 2*e := by
  constructor
  · intro h x hx y hy
    have xlo := Finset.min'_le s x hx
    have xhi := Finset.le_max' s x hx
    have ylo := Finset.min'_le s y hy
    have yhi := Finset.le_max' s y hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    have hh := (abs_le.mp (h _ (Finset.max'_mem s hs) _ (Finset.min'_mem s hs))).2
    linarith

/-- Exactly the proper colorings permit free *real* responses. The condition is pointwise
in the query, not a joint Euclidean error bound. Empty color classes need no constraints. -/
theorem real_decoder_iff {X Q C : Type*} [Fintype X] (v : X → Q → ℝ) (e : ℝ)
    (col : X → C) :
    (∃ d : C → Q → ℝ, ∀ x q, |d (col x) q - v x q| ≤ e) ↔
    ∀ x y, col x = col y → ∀ q, |v x q - v y q| ≤ 2*e := by
  classical
  constructor
  · rintro ⟨d,hd⟩ x y heq q
    have hx := abs_le.mp (hd x q)
    have hy := abs_le.mp (hd y q)
    rw [heq] at hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    let vals (c : C) (q : Q) :=
      ((Finset.univ : Finset X).filter fun x => col x = c).image (fun x => v x q)
    let d (c : C) (q : Q) := if hn : (vals c q).Nonempty then (vals c q).max' hn - e else 0
    refine ⟨d, ?_⟩
    intro x q
    let s := vals (col x) q
    have hx : v x q ∈ s := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hs : s.Nonempty := ⟨_,hx⟩
    have hd : d (col x) q = s.max' hs - e := dif_pos hs
    have hends := (endpoints_iff_spread s hs e).mpr (by
      intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      exact h i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) q)
    rw [hd]
    have lo := Finset.min'_le s _ hx
    have hi := Finset.le_max' s _ hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Convert the already checked squared Euclidean circumradius to its positive length. -/
theorem triangle_radius_units {e : ℝ} (he : 0 < e) :
    (2*e / Real.sqrt 3)^2 = 4*e^2/3 ∧ e < 2*e / Real.sqrt 3 := by
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · rw [div_pow, hsq]
    ring
  · apply (lt_div_iff hp).2
    have hlt : Real.sqrt 3 < 2 := by nlinarith
    nlinarith [mul_pos he (sub_pos.mpr hlt)]

end GSD31.Tolerance
