import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace UCFH.IntervalColoring

def Feasible {X Q C : Type*} (obs : X → Q → ℚ) (e : ℚ) (encode : X → C) : Prop :=
  ∃ decode : C → Q → ℚ, ∀ x q, |decode (encode x) q - obs x q| ≤ e

def Proper {X Q C : Type*} (obs : X → Q → ℚ) (e : ℚ) (encode : X → C) : Prop :=
  ∀ x y, encode x = encode y → ∀ q, |obs x q - obs y q| ≤ 2*e

theorem necessary {X Q C : Type*} (obs : X → Q → ℚ) (e : ℚ) (encode : X → C)
    (h : Feasible obs e encode) : Proper obs e encode := by
  obtain ⟨d,hd⟩ := h
  intro x y hxy q
  have hx := abs_le.mp (hd x q)
  have hy := abs_le.mp (hd y q)
  rw [hxy] at hx
  apply abs_le.mpr
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem finite_interval_center {X : Type*} (s : Finset X) (f : X → ℚ) (e : ℚ)
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ 2*e) :
    ∃ m : ℚ, ∀ x ∈ s, |m-f x| ≤ e := by
  classical
  by_cases hs : s.Nonempty
  · let vals := s.image f
    have hv : vals.Nonempty := hs.image f
    let low := vals.min' hv
    let high := vals.max' hv
    have hlo : low ∈ vals := Finset.min'_mem vals hv
    have hhi : high ∈ vals := Finset.max'_mem vals hv
    obtain ⟨xl, hxl, hel⟩ := Finset.mem_image.mp hlo
    obtain ⟨xh, hxh, heh⟩ := Finset.mem_image.mp hhi
    have hw := (abs_le.mp (h xh hxh xl hxl)).2
    rw [heh,hel] at hw
    refine ⟨(low+high)/2, ?_⟩
    intro x hx
    have hm : f x ∈ vals := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hl : low ≤ f x := Finset.min'_le vals _ hm
    have hh : f x ≤ high := Finset.le_max' vals _ hm
    apply abs_le.mpr
    constructor <;> linarith
  · refine ⟨0, ?_⟩
    intro x hx
    exact False.elim (hs ⟨x,hx⟩)

theorem sufficient {X Q C : Type*} [Fintype X] (obs : X → Q → ℚ) (e : ℚ)
    (encode : X → C) (h : Proper obs e encode) : Feasible obs e encode := by
  classical
  have choices (c : C) (q : Q) : ∃ m : ℚ, ∀ x, encode x = c → |m-obs x q| ≤ e := by
    let s := (Finset.univ : Finset X).filter fun x => encode x = c
    obtain ⟨m, hm⟩ := finite_interval_center s (fun x => obs x q) e (by
      intro x hx y hy
      exact h x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) q)
    exact ⟨m, fun x hx => hm x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)⟩
  exact ⟨fun c q => Classical.choose (choices c q),
    fun x q => Classical.choose_spec (choices (encode x) q) x rfl⟩

theorem feasible_iff_proper {X Q C : Type*} [Fintype X] (obs : X → Q → ℚ)
    (e : ℚ) (encode : X → C) : Feasible obs e encode ↔ Proper obs e encode :=
  ⟨necessary obs e encode, sufficient obs e encode⟩

#print axioms necessary
#print axioms finite_interval_center
#print axioms sufficient
#print axioms feasible_iff_proper

end UCFH.IntervalColoring
