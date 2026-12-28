import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Monoid.Defs

namespace GSD.Batch46.ClockedThresholdRows

def responseSetoid (f : P → V → Bool) : Setoid P where
  r p q := ∀ v, f p v = f q v
  iseqv := ⟨fun _ _ => rfl, fun h v => (h v).symm,
    fun h g v => (h v).trans (g v)⟩

abbrev Row (f : P → V → Bool) := Quotient (responseSetoid f)

/-- Same stored state forces identical decisions on every common suffix. -/
theorem stored_eq_same_response (f : P → V → Bool) (store : P → S)
    (decode : S → V → Bool) (correct : ∀ p v, decode (store p) v = f p v)
    {p q : P} (h : store p = store q) :
    (responseSetoid f).r p q := by
  intro v
  calc
    f p v = decode (store p) v := (correct p v).symm
    _ = decode (store q) v := congrArg (fun s => decode s v) h
    _ = f q v := correct q v

/-- One representative from each distinct row gives a distinct controller state. -/
theorem cut_card_lower (f : P → V → Bool) (store : P → S)
    (decode : S → V → Bool) (correct : ∀ p v, decode (store p) v = f p v)
    [Fintype (Row f)] [Fintype S] :
    Fintype.card (Row f) ≤ Fintype.card S := by
  classical
  let repr : Row f → P := fun r => Classical.choose (Quotient.exists_rep r)
  have hrepr (r : Row f) : Quotient.mk (responseSetoid f) (repr r) = r :=
    Classical.choose_spec (Quotient.exists_rep r)
  apply Fintype.card_le_of_injective (fun r => store (repr r))
  intro r s h
  rw [← hrepr r, ← hrepr s]
  exact Quotient.sound (stored_eq_same_response f store decode correct h)

def rowDecode (f : P → V → Bool) (r : Row f) (v : V) : Bool :=
  Quotient.liftOn r (fun p => f p v) (fun _ _ h => h v)

/-- Retaining the row class attains the lower bound at the abstract cut. -/
theorem row_decode_correct (f : P → V → Bool) (p : P) (v : V) :
    rowDecode f (Quotient.mk (responseSetoid f) p) v = f p v := rfl

/-- Exact minimum at a cut; the witness requires no free access to a new observation. -/
theorem cut_card_exact (f : P → V → Bool) [Fintype (Row f)] :
    (∃ (store : P → Row f) (decode : Row f → V → Bool),
        ∀ p v, decode (store p) v = f p v) ∧
    (∀ (S : Type*) [Fintype S] (store : P → S) (decode : S → V → Bool),
        (∀ p v, decode (store p) v = f p v) →
         Fintype.card (Row f) ≤ Fintype.card S) := by
  exact ⟨⟨Quotient.mk (responseSetoid f), rowDecode f, row_decode_correct f⟩,
    fun _ _ st dec h => cut_card_lower f st dec h⟩

/-- Appending one symbol gives a well-defined clock-specific class update.
    The compatibility equation says prepending it gives a legal old suffix. -/
def rowAdvance (f : P → V → Bool) (g : Q → W → Bool)
    (push : P → Q) (prepend : W → V)
    (compat : ∀ p w, g (push p) w = f p (prepend w)) (r : Row f) : Row g :=
  @Quotient.map P Q (responseSetoid f) (responseSetoid g) push (fun p q h => fun w =>
    (compat p w).trans ((h (prepend w)).trans (compat q w).symm)) r

theorem row_advance_correct (f : P → V → Bool) (g : Q → W → Bool)
    (push : P → Q) (prepend : W → V)
    (compat : ∀ p w, g (push p) w = f p (prepend w)) (p : P) :
    rowAdvance f g push prepend compat (Quotient.mk (responseSetoid f) p) =
      Quotient.mk (responseSetoid g) (push p) := rfl

/-- Associativity gives the compatibility equation for weighted thresholds. -/
theorem threshold_append_assoc {R : Type*} [Monoid R] [LE R]
    [DecidableRel ((· ≤ ·) : R → R → Prop)] (t p a w : R) :
    decide (t ≤ (p * a) * w) = decide (t ≤ p * (a * w)) := by
  rw [mul_assoc]

/-- Over a common ordered finite set, threshold rows are determined by rank. -/
theorem terminal_segment_card_iff {R : Type*} [LinearOrder R]
    (vs : Finset R) (c d : R) :
    (vs.filter (fun v => c ≤ v)).card = (vs.filter (fun v => d ≤ v)).card ↔
      (∀ v ∈ vs, (c ≤ v ↔ d ≤ v)) := by
  have hcd : c ≤ d → vs.filter (fun v => d ≤ v) ⊆ vs.filter (fun v => c ≤ v) := by
    intro h v hv
    have hv' := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv'.1, h.trans hv'.2⟩
  have hdc : d ≤ c → vs.filter (fun v => c ≤ v) ⊆ vs.filter (fun v => d ≤ v) := by
    intro h v hv
    have hv' := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv'.1, h.trans hv'.2⟩
  constructor
  · intro hc
    have hf : vs.filter (fun v => c ≤ v) = vs.filter (fun v => d ≤ v) := by
      rcases le_total c d with h | h
      · exact (Finset.eq_of_subset_of_card_le (hcd h) (le_of_eq hc)).symm
      · exact Finset.eq_of_subset_of_card_le (hdc h) (le_of_eq hc.symm)
    intro v hv
    have hm : v ∈ vs.filter (fun v => c ≤ v) ↔ v ∈ vs.filter (fun v => d ≤ v) := by rw [hf]
    simpa [Finset.mem_filter, hv] using hm
  · intro hh
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hh v h.1).mp h.2⟩, fun h => ⟨h.1, (hh v h.1).mpr h.2⟩⟩

#print axioms stored_eq_same_response
#print axioms cut_card_lower
#print axioms cut_card_exact
#print axioms row_decode_correct
#print axioms row_advance_correct
#print axioms threshold_append_assoc
#print axioms terminal_segment_card_iff

end GSD.Batch46.ClockedThresholdRows
