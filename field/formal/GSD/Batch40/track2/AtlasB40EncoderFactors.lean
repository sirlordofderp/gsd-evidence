import Information
import StableLabelBudget

/-! REV-005: the reverse factorization exists precisely when an encoder
keeps no extra distinctions within a full behavioral row. -/
namespace GSD40.EncoderFactors

open GSD29.StableLabelBudget UCFH.Information

/-- Unlike a decoder on an arbitrary carrier, a decoder on occurring rows
does not require an extra default encoder label, even with no starts. -/
theorem reverse_iff_on_rows {X A Q L : Type} {R : Q → Type}
    (f : A → X → X) (obs : X → (q : Q) → R q) (c : X → L) :
    Factors (rowOf f obs) c ↔ FiberConstant (rowOf f obs) c := by
  constructor
  · intro h x y same
    exact (factors_iff_fiber (rowOf f obs) c (c x)).1 h same
  · intro h
    classical
    let decode : Rows f obs → L := fun r => c r.property.choose
    refine ⟨decode, fun x => ?_⟩
    let r := rowOf f obs x
    have eq : rowOf f obs r.property.choose = rowOf f obs x :=
      Subtype.ext r.property.choose_spec.symm
    exact h eq

end GSD40.EncoderFactors
