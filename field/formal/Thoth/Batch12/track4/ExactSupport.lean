import Lean
-- C038 D4 line 11. Finite probability-one machines after passing to supports.
namespace CSC12.ExactSupport
variable {H S Z O : Type}
-- seen h s: positive mass after history h; next s z o: possible output after
-- continuation z from counted state s, independent of history given s.
def Exact (seen : H → S → Prop) (next : S → Z → O → Prop) (truth : H → Z → O) : Prop :=
  ∀ h s z o, seen h s → next s z o → o = truth h z

theorem overlap_forces_same {seen : H → S → Prop} {next : S → Z → O → Prop}
    {truth : H → Z → O} (ok : Exact seen next truth)
    (live : ∀ s z, ∃ o, next s z o) {h k s} (a : seen h s) (b : seen k s) :
    ∀ z, truth h z = truth k z := by
  intro z
  obtain ⟨o, ho⟩ := live s z
  exact (ok h s z o a ho).symm.trans (ok k s z o b ho)

theorem separated_have_disjoint_support {seen : H → S → Prop} {next : S → Z → O → Prop}
    {truth : H → Z → O} (ok : Exact seen next truth)
    (live : ∀ s z, ∃ o, next s z o) {h k} (sep : ∃ z, truth h z ≠ truth k z) :
    ¬ ∃ s, seen h s ∧ seen k s := by
  rintro ⟨s,a,b⟩
  obtain ⟨z, hz⟩ := sep
  exact hz (overlap_forces_same ok live a b z)

theorem representatives_injective {I : Type} {seen : H → S → Prop} {next : S → Z → O → Prop}
    {truth : H → Z → O} (ok : Exact seen next truth)
    (live : ∀ s z, ∃ o, next s z o) (hist : I → H) (rep : I → S)
    (occur : ∀ i, seen (hist i) (rep i))
    (sep : ∀ i j : I, i ≠ j → ∃ z, truth (hist i) z ≠ truth (hist j) z) :
    ∀ i j, rep i = rep j → i = j := by
  intro i j e
  apply Classical.byContradiction
  intro ne
  exact separated_have_disjoint_support ok live (sep i j ne)
    ⟨rep i, occur i, e.symm ▸ occur j⟩

end CSC12.ExactSupport
