import Mathlib.Data.Nat.ModEq

namespace GSD11.CoherentPowers

/-- Given an attainable cycle length not shorter than the path, decide agreement at the own-closure offset. -/
theorem agreement_iff (s l L : Nat) (hl : 0 < l) (hle : l ≤ L) :
    s % L = s % l ↔ L ∣ s - s % l := by
  have hsmall : s % l < L := lt_of_lt_of_le (Nat.mod_lt _ hl) hle
  have he : (s % l) % L = s % l := Nat.mod_eq_of_lt hsmall
  have h : s % l ≤ s := Nat.mod_le _ _
  change s % L = s % l ↔ _
  rw [← Nat.modEq_iff_dvd' h]
  change s % L = s % l ↔ (s % l) % L = s % L
  rw [he, eq_comm]

/-- Own closure is attainable, so any common offset must be its offset. -/
theorem consensus_iff {att : Nat → Prop} (s l : Nat) (hl : 0 < l)
    (own : att l) (bound : ∀ L, att L → l ≤ L) :
    (∃ i, ∀ L, att L → s % L = i) ↔ ∀ L, att L → L ∣ s - s % l := by
  constructor
  · rintro ⟨i,hi⟩ L hL
    exact (agreement_iff s l L hl (bound L hL)).mp ((hi L hL).trans (hi l own).symm)
  · intro hd
    exact ⟨s % l,fun L hL => (agreement_iff s l L hl (bound L hL)).mpr (hd L hL)⟩

end GSD11.CoherentPowers
