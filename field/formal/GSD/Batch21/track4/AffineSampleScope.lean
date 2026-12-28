import Mathlib.LinearAlgebra.FiniteDimensional

/- C80/G2. An external field/linear-flat contract and an anchor are given.
We model only the deterministic adequacy and ambiguity of sample support,
not uniformity, pseudorandom draws, sample complexity or row elimination. -/
namespace GSD.B21.AffineSampleScope

open Set

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def InFlat (anchor : V) (U : Submodule K V) (x : V) : Prop := x - anchor ∈ U

def DiffSpan (anchor : V) (samples : Set V) : Submodule K V :=
  Submodule.span K ((fun x => x - anchor) '' samples)

theorem sound_span {anchor : V} {samples : Set V} {U : Submodule K V}
    (heard : ∀ x ∈ samples, InFlat anchor U x) : DiffSpan anchor samples ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact heard x hx

theorem attained_iff_exact {anchor : V} {samples : Set V} {U : Submodule K V}
    [FiniteDimensional K U] (heard : ∀ x ∈ samples, InFlat anchor U x) :
    FiniteDimensional.finrank K (DiffSpan (K := K) anchor samples) = FiniteDimensional.finrank K U ↔
      DiffSpan anchor samples = U := by
  constructor
  · exact FiniteDimensional.eq_of_le_of_finrank_eq (sound_span heard)
  · intro he
    rw [he]

theorem certified_by_dimension {anchor : V} {samples : Set V} {U : Submodule K V}
    [FiniteDimensional K U] (d : Nat) (promise : FiniteDimensional.finrank K U = d)
    (heard : ∀ x ∈ samples, InFlat anchor U x)
    (rank : FiniteDimensional.finrank K (DiffSpan (K := K) anchor samples) = d) :
    ∀ x, InFlat anchor (DiffSpan (K := K) anchor samples) x ↔ InFlat anchor U x := by
  rw [(attained_iff_exact heard).mp (rank.trans promise.symm)]
  intro x
  rfl

/-- A proper enlargement accepts exactly the same observed sample sequence
as evidence of membership, but there is a query on which the two sources
disagree. This is support ambiguity, not equality of the distribution. -/
theorem larger_flat_alias {anchor : V} {samples : Set V} {U W : Submodule K V}
    (heard : ∀ x ∈ samples, InFlat anchor U x) (larger : U < W) :
    (∀ x ∈ samples, InFlat anchor W x) ∧
      ∃ x, InFlat anchor W x ∧ ¬ InFlat anchor U x := by
  constructor
  · exact fun x hx => larger.le (heard x hx)
  · obtain ⟨w, hw, hn⟩ := Set.exists_of_ssubset larger
    refine ⟨w + anchor, ?_, ?_⟩
    · simpa [InFlat] using hw
    · simpa [InFlat] using hn

end GSD.B21.AffineSampleScope
