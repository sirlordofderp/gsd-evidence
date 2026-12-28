import Mathlib.LinearAlgebra.Span

namespace CSC13.NamedRetention

variable {K X : Type*} [Semiring K] [AddCommMonoid X] [Module K X]

theorem named_scope_criterion (T : Set X) (V W : Submodule K X) (sub : W ≤ V) :
    (∀ t ∈ T, (t ∈ V ↔ t ∈ W)) ↔ Submodule.span K (T ∩ (V : Set X)) ≤ W := by
  rw [Submodule.span_le]
  constructor
  · intro h t ht
    exact (h t ht.1).mp ht.2
  · intro h t ht
    exact ⟨fun hv => h ⟨ht,hv⟩,fun hw => sub hw⟩

theorem subset_retains_both_witnesses {World A : Type*} (old kept : Set World)
    (sub : old ⊆ kept) (q : World → A) (x y : World) (hx : x ∈ old) (hy : y ∈ old)
    (different : q x ≠ q y) : ¬∃ a : A, ∀ z ∈ kept, q z = a := by
  intro ⟨a,h⟩
  exact different ((h x (sub hx)).trans (h y (sub hy)).symm)

end CSC13.NamedRetention
