import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.Wave25

universe u v w

variable {K : Type u} {V : Type v} {I : Type w}
variable [Field K] [AddCommGroup V] [Module K V]

def Invariant (ops : I → V →ₗ[K] V) (W : Submodule K V) : Prop :=
  ∀ i, ∀ x ∈ W, ops i x ∈ W

theorem invariant_iff_map_le
    (ops : I → V →ₗ[K] V) (W : Submodule K V) :
    Invariant ops W ↔ ∀ i, W.map (ops i) ≤ W := by
  constructor
  · intro h i y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
    rw [← hxy]
    exact h i x hx
  · intro h i x hx
    exact h i (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

theorem invariant_sup (ops : I → V →ₗ[K] V)
    (A B : Submodule K V) (hA : Invariant ops A) (hB : Invariant ops B) :
    Invariant ops (A ⊔ B) := by
  intro i x hx
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨ops i a, hA i a ha, ops i b, hB i b hb, rfl⟩

def observableClosure (ops : I → V →ₗ[K] V) (S : Set V) : Submodule K V where
  carrier := {x | ∀ W : Submodule K V, Invariant ops W → S ⊆ (W : Set V) → x ∈ W}
  zero_mem' := by
    intro W _ _
    exact W.zero_mem
  add_mem' := by
    intro x y hx hy W hw hs
    exact W.add_mem (hx W hw hs) (hy W hw hs)
  smul_mem' := by
    intro a x hx W hw hs
    exact W.smul_mem a (hx W hw hs)

theorem subset_observableClosure (ops : I → V →ₗ[K] V) (S : Set V) :
    S ⊆ (observableClosure ops S : Set V) := by
  intro x hx W _ hS
  exact hS hx

theorem observableClosure_le (ops : I → V →ₗ[K] V) (S : Set V)
    (W : Submodule K V) (hW : Invariant ops W) (hS : S ⊆ (W : Set V)) :
    observableClosure ops S ≤ W := by
  intro x hx
  exact hx W hW hS

theorem observableClosure_invariant (ops : I → V →ₗ[K] V) (S : Set V) :
    Invariant ops (observableClosure ops S) := by
  intro i x hx W hW hS
  exact hW i x (hx W hW hS)

theorem observableClosure_mono (ops : I → V →ₗ[K] V) {S T : Set V}
    (h : S ⊆ T) : observableClosure ops S ≤ observableClosure ops T := by
  apply observableClosure_le ops S (observableClosure ops T)
  · exact observableClosure_invariant ops T
  · intro x hx
    exact subset_observableClosure ops T (h hx)

theorem observableClosure_union (ops : I → V →ₗ[K] V) (S T : Set V) :
    observableClosure ops (S ∪ T) = observableClosure ops S ⊔ observableClosure ops T := by
  apply le_antisymm
  · apply observableClosure_le ops (S ∪ T)
    · exact invariant_sup ops _ _ (observableClosure_invariant ops S)
        (observableClosure_invariant ops T)
    · intro x hx
      rcases hx with hxS | hxT
      · exact Submodule.mem_sup.mpr
          ⟨x, subset_observableClosure ops S hxS, 0, (observableClosure ops T).zero_mem, add_zero x⟩
      · exact Submodule.mem_sup.mpr
          ⟨0, (observableClosure ops S).zero_mem, x, subset_observableClosure ops T hxT, zero_add x⟩
  · apply sup_le
    · exact observableClosure_mono ops (fun _ hx => Or.inl hx)
    · exact observableClosure_mono ops (fun _ hx => Or.inr hx)

#print axioms invariant_iff_map_le
#print axioms invariant_sup
#print axioms subset_observableClosure
#print axioms observableClosure_le
#print axioms observableClosure_invariant
#print axioms observableClosure_mono
#print axioms observableClosure_union

end UCFH.Wave25
