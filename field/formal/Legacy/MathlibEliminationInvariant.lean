import MathlibEchelonCertificate
import Mathlib.Data.ZMod.Basic

namespace UCFH.EliminationInvariant

open BigOperators
variable {K X Y I J : Type*} [Field K] [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y]

def graphEntry (L : X →ₗ[K] Y) (label : X) (column : Y) : Prop :=
  L label = column

theorem add_graph_entries (L : X →ₗ[K] Y) {l q : X} {c p : Y}
    (h₁ : graphEntry L l c) (h₂ : graphEntry L q p) :
    graphEntry L (l + q) (c + p) := by
  unfold graphEntry at *
  rw [map_add, h₁, h₂]

theorem zero_graph_entry_is_relation (L : X →ₗ[K] Y) {l : X}
    (h : graphEntry L l 0) : l ∈ LinearMap.ker L :=
  LinearMap.mem_ker.mpr h

theorem replacement_span (W : Submodule K Y) (c p : Y) (hp : p ∈ W) :
    W ⊔ Submodule.span K ({c + p} : Set Y) = W ⊔ Submodule.span K ({c} : Set Y) := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    intro z hz
    have he : z = c + p := hz
    subst z
    exact (W ⊔ Submodule.span K ({c} : Set Y)).add_mem
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton c))) (Submodule.mem_sup_left hp)
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    intro z hz
    have he : z = c := hz
    subst z
    have h := (W ⊔ Submodule.span K ({c+p} : Set Y)).sub_mem
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton (c+p)))) (Submodule.mem_sup_left hp)
    rwa [add_sub_cancel_right] at h

theorem reduced_zero_no_growth (W : Submodule K Y) (c p : Y)
    (hp : p ∈ W) (hz : c + p = 0) :
    W ⊔ Submodule.span K ({c} : Set Y) = W := by
  rw [← replacement_span W c p hp, hz]
  apply le_antisymm
  · apply sup_le le_rfl
    apply Submodule.span_le.mpr
    intro x hx
    have he : x = 0 := hx
    rw [he]
    exact W.zero_mem
  · exact le_sup_left

theorem complete_kernel_of_coordinates [Fintype I] [Fintype J]
    (L : X →ₗ[K] Y) (pivots : I → X) (relations : J → X)
    (hind : LinearIndependent K (fun i => L (pivots i)))
    (hz : ∀ j, L (relations j) = 0)
    (hcover : ∀ x : X, ∃ (a : I → K) (b : J → K),
      x = (∑ i, a i • pivots i) + ∑ j, b j • relations j) :
    LinearMap.ker L = Submodule.span K (Set.range relations) := by
  apply le_antisymm
  · intro x hx
    have hzero : L x = 0 := LinearMap.mem_ker.mp hx
    rcases hcover x with ⟨a, b, he⟩
    have hsum : (∑ i, a i • L (pivots i)) = 0 := by
      rw [he, map_add, map_sum, map_sum] at hzero
      simpa only [map_smul, hz, smul_zero, Finset.sum_const_zero, add_zero] using hzero
    have ha := Fintype.linearIndependent_iff.mp hind a hsum
    rw [he]
    simp only [ha, zero_smul, Finset.sum_const_zero, zero_add]
    apply Submodule.sum_mem
    intro j _
    exact (Submodule.span K (Set.range relations)).smul_mem _
      (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (hz j)

theorem complete_kernel_of_span [Fintype I] [Fintype J]
    (L : X →ₗ[K] Y) (pivots : I → X) (relations : J → X)
    (hind : LinearIndependent K (fun i => L (pivots i)))
    (hz : ∀ j, L (relations j) = 0)
    (hcover : Submodule.span K (Set.range pivots) ⊔
      Submodule.span K (Set.range relations) = ⊤) :
    LinearMap.ker L = Submodule.span K (Set.range relations) := by
  apply complete_kernel_of_coordinates L pivots relations hind hz
  intro x
  have hx : x ∈ Submodule.span K (Set.range pivots) ⊔
      Submodule.span K (Set.range relations) := by rw [hcover]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨p, hp, r, hr, he⟩
  rcases (mem_span_range_iff_exists_fun K).mp hp with ⟨a, ha⟩
  rcases (mem_span_range_iff_exists_fun K).mp hr with ⟨b, hb⟩
  exact ⟨a, b, by rw [ha, hb]; exact he.symm⟩

#print axioms add_graph_entries
#print axioms zero_graph_entry_is_relation
#print axioms replacement_span
#print axioms reduced_zero_no_growth
#print axioms complete_kernel_of_coordinates
#print axioms complete_kernel_of_span

end UCFH.EliminationInvariant
