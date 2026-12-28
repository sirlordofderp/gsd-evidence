import Mathlib.Tactic
namespace Review.Faults
open Finset
variable {I : Type} [DecidableEq I]

theorem divide (s : Finset I) (a b : ℕ) (h : s.card ≤ a+b) :
    ∃ t : Finset I, t ⊆ s ∧ t.card ≤ a ∧ (s \ t).card ≤ b := by
  obtain ⟨t,hs,ht⟩ := le_card_iff_exists_subset_card.mp (show min a s.card ≤ s.card from min_le_right _ _)
  exact ⟨t,hs,ht.le.trans (min_le_left _ _),by rw [card_sdiff hs,ht]; omega⟩

theorem fault_sets (s : Finset I) (e t : ℕ) :
    (∃ E A B : Finset I, E.card ≤ e ∧ A.card ≤ t ∧ B.card ≤ t ∧ s ⊆ E ∪ A ∪ B) ↔
    s.card ≤ 2*t+e := by
  constructor
  · rintro ⟨E,A,B,he,ha,hb,hs⟩
    have z := card_le_card hs
    have k := card_union_le E A
    have l := card_union_le (E ∪ A) B
    omega
  · intro h
    obtain ⟨E,_,he,h'⟩ := divide s e (t+t) (by omega)
    obtain ⟨A,_,ha,hb⟩ := divide (s \ E) t t h'
    refine ⟨E,A,(s \ E) \ A,he,ha,hb,?_⟩
    intro i hi
    simp only [mem_union,mem_sdiff]
    tauto

theorem joint_reports [Fintype I] (x y δ : I → ℝ) (hn : ∀ i, 0 ≤ δ i) (e t : ℕ) :
    (∃ (E A B : Finset I) (v : I → ℝ),
      E.card ≤ e ∧ A.card ≤ t ∧ B.card ≤ t ∧
      (∀ i, i ∉ E → i ∉ A → |v i - x i| ≤ δ i) ∧
      (∀ i, i ∉ E → i ∉ B → |v i - y i| ≤ δ i)) ↔
    (univ.filter fun i => 2*δ i < |x i - y i|).card ≤ 2*t+e := by
  rw [← fault_sets]
  constructor
  · rintro ⟨E,A,B,v,he,ha,hb,hx,hy⟩
    refine ⟨E,A,B,he,ha,hb,?_⟩
    intro i hi
    by_contra h
    simp only [mem_union,not_or] at h
    have p := abs_le.mp (hx i h.1.1 h.1.2)
    have q := abs_le.mp (hy i h.1.1 h.2)
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith,by linarith⟩)) (mem_filter.mp hi).2
  · rintro ⟨E,A,B,he,ha,hb,hs⟩
    let v := fun i => if i ∈ A then y i else if i ∈ B then x i else (x i+y i)/2
    have ok (i : I) (iE : i ∉ E) (iA : i ∉ A) (iB : i ∉ B) :
        |x i-y i| ≤ 2*δ i := by
      by_contra! bad
      have k := hs (mem_filter.mpr ⟨mem_univ i,bad⟩)
      simp [iA,iB,iE] at k
    refine ⟨E,A,B,v,he,ha,hb,?_,?_⟩
    · intro i iE iA
      by_cases iB : i ∈ B
      · simpa [v,iA,iB] using hn i
      · have k := abs_le.mp (ok i iE iA iB)
        simp only [v,if_neg iA,if_neg iB]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro i iE iB
      by_cases iA : i ∈ A
      · simpa [v,iA] using hn i
      · have k := abs_le.mp (ok i iE iA iB)
        simp only [v,if_neg iA,if_neg iB]
        exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem paths (k D m total : ℕ) (hk : 2 ≤ k)
    (h : m + (k-1)*max m (D-m) ≤ total) :
    D/2 + (k-1)*((D+1)/2) ≤ total := by
  by_cases p : m ≤ D/2
  · have a : D-m = (D+1)/2 + (D/2-m) := by omega
    rw [max_eq_right (by omega : m ≤ D-m),a,Nat.mul_add] at h
    have b := Nat.mul_le_mul_right (D/2-m) (by omega : 1 ≤ k-1)
    omega
  · have b := Nat.mul_le_mul_left (k-1) (by omega : (D+1)/2 ≤ max m (D-m))
    omega

theorem cactus (d t e : ℕ) (hd : d ≥ 1) :
    e+(d-1)*(t+1)+(2*t+1) = (t+1)*d+t+e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring

#print axioms divide
#print axioms fault_sets
#print axioms joint_reports
#print axioms paths
#print axioms cactus
end Review.Faults
