import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.Wave26

universe u v w
variable {K : Type u} {V : Type v} {I : Type w}
variable [Field K] [AddCommGroup V] [Module K V]

def Invariant (ops : I → V →ₗ[K] V) (W : Submodule K V) : Prop :=
  ∀ i, ∀ x ∈ W, ops i x ∈ W

def wordApply (ops : I → V →ₗ[K] V) : List I → V → V
  | [], x => x
  | i :: tail, x => ops i (wordApply ops tail x)

def wordImages (ops : I → V →ₗ[K] V) (S : Set V) : Set V :=
  {y | ∃ w : List I, ∃ x ∈ S, wordApply ops w x = y}

def wordSpan (ops : I → V →ₗ[K] V) (S : Set V) : Submodule K V :=
  Submodule.span K (wordImages ops S)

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

theorem wordApply_mem (ops : I → V →ₗ[K] V) (W : Submodule K V)
    (hW : Invariant ops W) (x : V) (hx : x ∈ W) (w : List I) :
    wordApply ops w x ∈ W := by
  induction w with
  | nil => exact hx
  | cons i tail ih => exact hW i (wordApply ops tail x) ih

theorem wordImage_mem_wordSpan (ops : I → V →ₗ[K] V) (S : Set V)
    (w : List I) (x : V) (hx : x ∈ S) :
    wordApply ops w x ∈ wordSpan ops S := by
  change wordApply ops w x ∈ Submodule.span K (wordImages ops S)
  apply Submodule.subset_span
  exact ⟨w, x, hx, rfl⟩

theorem subset_wordSpan (ops : I → V →ₗ[K] V) (S : Set V) :
    S ⊆ (wordSpan ops S : Set V) := by
  intro x hx
  exact wordImage_mem_wordSpan ops S [] x hx

theorem wordSpan_invariant (ops : I → V →ₗ[K] V) (S : Set V) :
    Invariant ops (wordSpan ops S) := by
  intro i x hx
  have hle : wordSpan ops S ≤ Submodule.comap (ops i) (wordSpan ops S) := by
    change Submodule.span K (wordImages ops S) ≤ Submodule.comap (ops i) (wordSpan ops S)
    apply Submodule.span_le.mpr
    intro y hy
    rcases hy with ⟨w, z, hz, rfl⟩
    change ops i (wordApply ops w z) ∈ wordSpan ops S
    exact wordImage_mem_wordSpan ops S (i :: w) z hz
  have hm : x ∈ Submodule.comap (ops i) (wordSpan ops S) := hle hx
  exact hm

theorem wordSpan_le (ops : I → V →ₗ[K] V) (S : Set V)
    (W : Submodule K V) (hW : Invariant ops W) (hS : S ⊆ (W : Set V)) :
    wordSpan ops S ≤ W := by
  change Submodule.span K (wordImages ops S) ≤ W
  apply Submodule.span_le.mpr
  intro y hy
  rcases hy with ⟨w, x, hx, rfl⟩
  exact wordApply_mem ops W hW x (hS hx) w

theorem wordSpan_eq_observableClosure (ops : I → V →ₗ[K] V) (S : Set V) :
    wordSpan ops S = observableClosure ops S := by
  apply le_antisymm
  · intro x hx W hW hS
    have hle : wordSpan ops S ≤ W := wordSpan_le ops S W hW hS
    exact hle hx
  · intro x hx
    exact hx (wordSpan ops S) (wordSpan_invariant ops S) (subset_wordSpan ops S)

theorem wordImages_mem_least (ops : I → V →ₗ[K] V) (S : Set V)
    (w : List I) (x : V) (hx : x ∈ S) :
    wordApply ops w x ∈ observableClosure ops S := by
  rw [← wordSpan_eq_observableClosure ops S]
  exact wordImage_mem_wordSpan ops S w x hx

#print axioms wordApply_mem
#print axioms wordImage_mem_wordSpan
#print axioms subset_wordSpan
#print axioms wordSpan_invariant
#print axioms wordSpan_le
#print axioms wordSpan_eq_observableClosure
#print axioms wordImages_mem_least

end UCFH.Wave26
