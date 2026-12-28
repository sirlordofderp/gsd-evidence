import Mathlib.Order.Basic

namespace GSD08.IncidentReports
variable {V : Type} [LinearOrder V]

/-- Left tag: an oriented edge in canonical order. Right tag: a private report
from an isolated vertex. Only support and sign are used, never exact weights. -/
def allowed (adj : V → V → Prop) (p : V) : Sum (V × V) V → Prop
  | .inl (a,b) => a < b ∧ adj a b ∧ (p = a ∨ p = b)
  | .inr a => p = a ∧ ∀ b, ¬ adj a b

def positive (p : V) : Sum (V × V) V → Prop
  | .inl (a,_) => p = a
  | .inr _ => False

def conflict (adj : V → V → Prop) (p q : V) : Prop :=
  ∃ o, allowed adj p o ∧ allowed adj q o ∧ ¬ (positive p o ↔ positive q o)

theorem total_support (adj : V → V → Prop)
    (symm : ∀ {p q}, adj p q → adj q p) (ir : ∀ p, ¬adj p p)
    (p : V) : ∃ o, allowed adj p o := by
  classical
  by_cases h : ∃ q, adj p q
  · obtain ⟨q,hq⟩ := h
    rcases lt_trichotomy p q with h|h|h
    · exact ⟨.inl (p,q), h,hq,Or.inl rfl⟩
    · exact (ir q (h ▸ hq)).elim
    · exact ⟨.inl (q,p), h,symm hq,Or.inr rfl⟩
  · exact ⟨.inr p,rfl,fun q hq => h ⟨q,hq⟩⟩

theorem exact_conflict (adj : V → V → Prop)
    (symm : ∀ {p q}, adj p q → adj q p) (ir : ∀ p, ¬adj p p)
    (p q : V) : conflict adj p q ↔ adj p q := by
  constructor
  · rintro ⟨o, hp, hq, ne⟩
    cases o with
    | inr a => exact (ne Iff.rfl).elim
    | inl edge =>
      rcases edge with ⟨a,b⟩
      obtain ⟨_,ab, hp⟩ := hp
      obtain ⟨_,_, hq⟩ := hq
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact (ne Iff.rfl).elim
      · exact ab
      · exact symm ab
      · exact (ne Iff.rfl).elim
  · intro h
    rcases lt_trichotomy p q with lt|eq|lt
    · exact ⟨.inl (p,q), ⟨lt,h,Or.inl rfl⟩,⟨lt,h,Or.inr rfl⟩,
        fun H => lt.ne' (H.mp rfl)⟩
    · exact (ir q (eq ▸ h)).elim
    · exact ⟨.inl (q,p), ⟨lt,symm h,Or.inr rfl⟩,⟨lt,symm h,Or.inl rfl⟩,
        fun H => lt.ne' (H.mpr rfl)⟩
end GSD08.IncidentReports
