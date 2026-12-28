import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Quotient

namespace UCFH.PatchCardinality

variable {K Q M X V : Type*}

theorem alphabet_of_exact_surjective
    [Fintype Q] [Fintype M]
    (required : X → Q) (hs : Function.Surjective required)
    (send : X → M) (decode : M → Q)
    (correct : ∀ x, decode (send x) = required x) :
    Fintype.card Q ≤ Fintype.card M := by
  let rep : Q → X := fun q => Classical.choose (hs q)
  have hrep : ∀ q, required (rep q) = q := fun q => Classical.choose_spec (hs q)
  have hdecode : ∀ q, decode (send (rep q)) = q := by
    intro q
    exact (correct (rep q)).trans (hrep q)
  apply Fintype.card_le_of_injective (fun q => send (rep q))
  intro q q' h
  exact (hdecode q).symm.trans ((congrArg decode h).trans (hdecode q'))

theorem field_power_of_exact_surjective
    [Field K] [Fintype K] [AddCommGroup Q] [Module K Q] [Fintype Q] [Fintype M]
    (required : X → Q) (hs : Function.Surjective required)
    (send : X → M) (decode : M → Q)
    (correct : ∀ x, decode (send x) = required x) :
    Fintype.card K ^ FiniteDimensional.finrank K Q ≤ Fintype.card M := by
  rw [← card_eq_pow_finrank (K := K) (V := Q)]
  exact alphabet_of_exact_surjective required hs send decode correct

-- A is the old kernel. Fix the old summary to zero, so input ranges over A.
-- B is the kernel of the new readout bank in the original vector space.
-- Inside that fiber the required output classes are A / (A ∩ B).
theorem old_fiber_patch_bound
    [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype M]
    (A B : Submodule K V)
    [Fintype (A ⧸ B.comap A.subtype)]
    (send : A → M) (decode : M → (A ⧸ B.comap A.subtype))
    (correct : ∀ x, decode (send x) = (B.comap A.subtype).mkQ x) :
    Fintype.card K ^ FiniteDimensional.finrank K (A ⧸ B.comap A.subtype) ≤
      Fintype.card M :=
  field_power_of_exact_surjective
    (B.comap A.subtype).mkQ (Submodule.mkQ_surjective (B.comap A.subtype))
    send decode correct

#print axioms alphabet_of_exact_surjective
#print axioms field_power_of_exact_surjective
#print axioms old_fiber_patch_bound

end UCFH.PatchCardinality
