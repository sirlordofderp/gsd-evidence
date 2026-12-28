import Mathlib.Tactic

namespace GSD19.DriftSupport

-- Full Cartesian support, without any probability or likelihood assumption.
theorem effective_support {A : Type*} [AddCommGroup A] (D E : Set A) (r y : A) :
    (∃ s ∈ D, ∃ t ∈ E, y = r - s + t) ↔
    (∃ k, (∃ s ∈ D, ∃ t ∈ E, k = s-t) ∧ r = y+k) := by
  constructor
  · rintro ⟨s,hs,t,ht,rfl⟩
    exact ⟨s-t, ⟨s,hs,t,ht,rfl⟩, by abel⟩
  · rintro ⟨_,⟨s,hs,t,ht,rfl⟩,hr⟩
    exact ⟨s,hs,t,ht, by rw [hr]; abel⟩

theorem parity_survives_even_drift {A : Type*} [AddCommGroup A] (parity : A →+ ZMod 2)
    (D : Set A) (even : ∀ s ∈ D, parity s = 0) (r s : A) (hs : s ∈ D) :
    parity (r-s) = parity r := by rw [map_sub, even s hs, sub_zero]

theorem mixed_parity_forbids_no_cache {A : Type*} [AddCommGroup A] (parity : A →+ ZMod 2)
    (D : Set A) (s t : A) (hs : s ∈ D) (ht : t ∈ D) (mixed : parity s ≠ parity t) :
    ¬ ∃ read : A → ZMod 2, ∀ r d : A, d ∈ D → read (r-d) = parity r := by
  rintro ⟨read,h⟩
  have a := h s s hs
  have b := h t t ht
  simp only [sub_self] at a b
  exact mixed (a.symm.trans b)

-- The auxiliary order chooses one representative of {r,-r}, not a physical coordinate.
theorem reflection_bit_recovers {A : Type*} [AddCommGroup A] [LinearOrder A]
    (r y : A) (hy : y=r ∨ y= -r) :
    (if r ≤ -r then min y (-y) else max y (-y)) = r := by
  rcases hy with hy | hy
  · by_cases h : r ≤ -r
    · simp [hy, h, min_eq_left h]
    · simp [hy, h, max_eq_left (le_of_not_ge h)]
  · by_cases h : r ≤ -r
    · simp [hy, h, min_eq_right h]
    · simp [hy, h, max_eq_right (le_of_not_ge h)]

theorem reflection_requires_nonconstant_cache {A C : Type*} [AddCommGroup A]
    (r : A) (ne : r ≠ -r) (cache : A → C) (read : C → A → A)
    (ok : ∀ t y, y=t ∨ y= -t → read (cache t) y = t) : cache r ≠ cache (-r) := by
  intro h
  apply ne
  calc
    r = read (cache r) r := (ok r r (Or.inl rfl)).symm
    _ = read (cache (-r)) r := by rw [h]
    _ = -r := ok (-r) r (Or.inr (by simp))

end GSD19.DriftSupport
