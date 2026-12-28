import Mathlib.Data.Set.Lattice

namespace GSD6.Gen104
variable {V : Type*}
abbrev Mask (V : Type*) := Set V
/-- Positive point masks contain the support; a negative point must miss some support bit. -/
def Fits (S : Mask V) (pos neg : Set (Mask V)) : Prop :=
  (∀ p ∈ pos, S ⊆ p) ∧ ∀ n ∈ neg, ¬ S ⊆ n
def Top (pos : Set (Mask V)) : Mask V := {i | ∀ p ∈ pos, i ∈ p}

theorem fits_iff (S : Mask V) (pos neg : Set (Mask V)) :
    Fits S pos neg ↔ S ⊆ Top pos ∧ ∀ n ∈ neg, ¬ S ⊆ n := by
  constructor
  · intro h
    exact ⟨fun _ hi p hp => h.1 p hp hi, h.2⟩
  · intro h
    exact ⟨fun p hp _ hi => h.1 hi p hp,h.2⟩

theorem exists_consistent (pos neg : Set (Mask V)) :
    (∃ S, Fits S pos neg) ↔ ∀ n ∈ neg, ¬ Top pos ⊆ n := by
  constructor
  · rintro ⟨S,h⟩ n hn htop
    exact h.2 n hn (((fits_iff S pos neg).mp h).1.trans htop)
  · intro h
    exact ⟨Top pos,(fits_iff _ _ _).mpr ⟨fun _ e => e,h⟩⟩

theorem positive_possible (pos neg : Set (Mask V)) (q : Mask V) :
    (∃ S, Fits S pos neg ∧ S ⊆ q) ↔ ∀ n ∈ neg, ¬ Top pos ∩ q ⊆ n := by
  constructor
  · rintro ⟨S,h,hq⟩ n hn hsub
    exact h.2 n hn (fun _ hi => hsub ⟨((fits_iff _ _ _).mp h).1 hi,hq hi⟩)
  · intro h
    exact ⟨Top pos ∩ q,(fits_iff _ _ _).mpr ⟨fun _ hi => hi.1,h⟩,fun _ hi => hi.2⟩

theorem negative_possible (pos neg : Set (Mask V)) (q : Mask V) :
    (∃ S, Fits S pos neg ∧ ¬ S ⊆ q) ↔
    (∀ n ∈ neg, ¬ Top pos ⊆ n) ∧ ¬ Top pos ⊆ q := by
  constructor
  · rintro ⟨S,h,hnq⟩
    exact ⟨(exists_consistent _ _).mp ⟨S,h⟩,fun hq => hnq (((fits_iff _ _ _).mp h).1.trans hq)⟩
  · rintro ⟨h,hnq⟩
    exact ⟨Top pos,(fits_iff _ _ _).mpr ⟨fun _ e => e,h⟩,hnq⟩

/-- Monotone disjunction with support S is true when the support meets the point.
    Complement the observed masks and exchange positive and negative labels. -/
def OrFits (S : Mask V) (pos neg : Set (Mask V)) : Prop :=
  (∀ p ∈ pos, ∃ i ∈ S, i ∈ p) ∧ ∀ n ∈ neg, ¬ ∃ i ∈ S, i ∈ n

def Flipped (D : Set (Mask V)) : Set (Mask V) := (fun m : Mask V => mᶜ) '' D

theorem no_hit_iff (S p : Mask V) : (¬ ∃ i ∈ S, i ∈ p) ↔ S ⊆ pᶜ := by
  constructor
  · intro h i hi hip
    exact h ⟨i,hi,hip⟩
  · rintro h ⟨i,hi,hip⟩
    exact h hi hip

theorem disjunction_dual (S : Mask V) (pos neg : Set (Mask V)) :
    OrFits S pos neg ↔ Fits S (Flipped neg) (Flipped pos) := by
  classical
  constructor
  · rintro ⟨hpos,hneg⟩
    constructor
    · rintro _ ⟨m,hm,rfl⟩
      exact (no_hit_iff S m).mp (hneg m hm)
    · rintro _ ⟨m,hm,rfl⟩ h
      exact (no_hit_iff S m).mpr h (hpos m hm)
  · rintro ⟨hn,hp⟩
    constructor
    · intro m hm
      by_contra h
      exact hp _ ⟨m,hm,rfl⟩ ((no_hit_iff S m).mp h)
    · intro m hm
      exact (no_hit_iff S m).mpr (hn _ ⟨m,hm,rfl⟩)

end GSD6.Gen104
#print axioms GSD6.Gen104.fits_iff
#print axioms GSD6.Gen104.exists_consistent
#print axioms GSD6.Gen104.positive_possible
#print axioms GSD6.Gen104.negative_possible

#print axioms GSD6.Gen104.no_hit_iff
#print axioms GSD6.Gen104.disjunction_dual
