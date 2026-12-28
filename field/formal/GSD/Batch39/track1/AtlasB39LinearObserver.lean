import MathlibSpanReadout
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual
import Mathlib.LinearAlgebra.Isomorphisms

/-! Rows of a fixed bank of linear terminal tests. All vectors are eligible
in the unrestricted count; a separate starting set need not meet each coset. -/
namespace GSD39.LinearObserver

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev TestBank (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  Set (Module.Dual K V)

def response (S : TestBank K V) : V →ₗ[K] (S → K) where
  toFun x f := f.val x
  map_add' x y := funext fun f => map_add f.val x y
  map_smul' c x := funext fun f => map_smul f.val c x

abbrev invisible (S : TestBank K V) := (Submodule.span K S).dualCoannihilator
abbrev Rows (S : TestBank K V) := LinearMap.range (response S)

theorem response_eq_iff (S : TestBank K V) (x y : V) :
    response S x = response S y ↔ x - y ∈ invisible S := by
  have agree : response S x = response S y ↔ UCFH.ReadoutSpan.Agrees S x y :=
    ⟨fun h f hf => congrFun h ⟨f,hf⟩, fun h => funext fun f => h f.val f.property⟩
  rw [agree, ← UCFH.ReadoutSpan.agrees_span_iff S x y,
    UCFH.ReadoutSpan.agrees_iff_difference_in_kernels, Submodule.mem_dualCoannihilator]
  simp only [LinearMap.mem_ker]
  rfl

private theorem kernel (S : TestBank K V) : LinearMap.ker (response S) = invisible S := by
  ext x
  rw [LinearMap.mem_ker, ← map_zero (response S), response_eq_iff, sub_zero]

noncomputable def quotientEquivRows (S : TestBank K V) : (V ⧸ invisible S) ≃ₗ[K] Rows S :=
  (Submodule.quotEquivOfEq _ _ (kernel S).symm).trans (response S).quotKerEquivRange

theorem quotient_sends_to_response (S : TestBank K V) (x : V) :
    (quotientEquivRows S ((invisible S).mkQ x)).val = response S x := by
  simp only [quotientEquivRows, Submodule.mkQ_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]

open FiniteDimensional

theorem row_rank [FiniteDimensional K V] (S : TestBank K V) :
    finrank K (Rows S) = finrank K (Submodule.span K S) := by
  rw [← (quotientEquivRows S).finrank_eq]
  have a := Submodule.finrank_quotient_add_finrank (invisible S)
  have b := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span K S)
  exact Nat.add_right_cancel (a.trans b.symm)

theorem full_row_count [Fintype K] [FiniteDimensional K V] (S : TestBank K V) :
    Nat.card (Rows S) = Fintype.card K ^ finrank K (Submodule.span K S) := by
  classical
  letI : Fintype (Rows S) :=
    Fintype.ofEquiv _ (FiniteDimensional.finBasis K (Rows S)).equivFun.toEquiv.symm
  rw [Nat.card_eq_fintype_card, card_eq_pow_finrank (K := K), row_rank]

theorem restricted_rows_iff_meets_cosets (S : TestBank K V) (starts : Set V) :
    response S '' starts = Set.range (response S) ↔
      ∀ x : V, ∃ y ∈ starts, x - y ∈ invisible S := by
  constructor
  · intro cover x
    have mem : response S x ∈ response S '' starts := cover.symm ▸ Set.mem_range_self x
    obtain ⟨y, hy, eq⟩ := mem
    exact ⟨y, hy, (response_eq_iff S x y).mp eq.symm⟩
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨y, _, rfl⟩
      exact Set.mem_range_self y
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y, hy, same⟩ := h x
      exact ⟨y, hy, ((response_eq_iff S x y).mpr same).symm⟩

end GSD39.LinearObserver
