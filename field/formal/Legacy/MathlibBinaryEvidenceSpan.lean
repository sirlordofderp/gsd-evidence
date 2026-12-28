import MathlibBinaryEvidence
import Mathlib.LinearAlgebra.Dual

namespace UCFH.BinaryEvidenceSpan

open UCFH.BinaryEvidence

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable [FiniteDimensional (ZMod 2) V]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def evaluateAt (v : V) : Row (V := V) →ₗ[ZMod 2] ZMod 2 where
  toFun := fun r => r v
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem invisible_iff_coannihilator (S : Set (Row (V := V))) (v : V) :
    invisible S v ↔ v ∈ (Submodule.span (ZMod 2) S).dualCoannihilator := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h r hr
    have hle : Submodule.span (ZMod 2) S ≤ LinearMap.ker (evaluateAt v) := by
      apply Submodule.span_le.mpr
      intro a ha
      exact LinearMap.mem_ker.mpr (h a ha)
    exact LinearMap.mem_ker.mp (hle hr)
  · intro h r hr
    exact h r (Submodule.subset_span hr)

theorem span_iff_common_kernel (S : Set (Row (V := V))) (g : Row (V := V)) :
    g ∈ Submodule.span (ZMod 2) S ↔ ∀ v, invisible S v → g v = 0 := by
  let W : Subspace (ZMod 2) (Module.Dual (ZMod 2) V) := Submodule.span (ZMod 2) S
  have hW : W.dualCoannihilator.dualAnnihilator = W :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  change g ∈ W ↔ _
  rw [← hW, Submodule.mem_dualAnnihilator]
  constructor
  · intro h v hv
    exact h v ((invisible_iff_coannihilator S v).mp hv)
  · intro h v hv
    exact h v ((invisible_iff_coannihilator S v).mpr hv)

theorem outside_span_certificate (S : Set (Row (V := V))) (g : Row (V := V))
    (hg : g ∉ Submodule.span (ZMod 2) S) :
    ∃ v, invisible S v ∧ g v = 1 :=
  witness_from_nonimplication S g (fun h => hg ((span_iff_common_kernel S g).mpr h))

theorem exact_decoder_iff_span (S : Set (Row (V := V))) (g : Row (V := V)) :
    (∃ decode : (↥S → ZMod 2) → ZMod 2, ∀ x, decode (observes S x) = g x) ↔
      g ∈ Submodule.span (ZMod 2) S := by
  constructor
  · intro hex
    by_contra hout
    rcases outside_span_certificate S g hout with ⟨v, hv, ht⟩
    exact no_exact_decoder_of_witness S g v hv ht hex
  · intro hin
    exact ⟨decoder S g, decoder_exact_of_kernel S g ((span_iff_common_kernel S g).mp hin)⟩

#print axioms invisible_iff_coannihilator
#print axioms span_iff_common_kernel
#print axioms outside_span_certificate
#print axioms exact_decoder_iff_span

end UCFH.BinaryEvidenceSpan
