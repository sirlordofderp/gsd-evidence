import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

open Module FiniteDimensional

namespace UCFH.Wave27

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


section Rank

variable [FiniteDimensional K V]

theorem least_feasible_rank (ops : I → V →ₗ[K] V) (S : Set V)
    (W : Submodule K V) (hW : Invariant ops W) (hS : S ⊆ (W : Set V)) :
    finrank K (wordSpan ops S) ≤ finrank K W :=
  Submodule.finrank_mono (wordSpan_le ops S W hW hS)

theorem minimum_rank_attained (ops : I → V →ₗ[K] V) (S : Set V) :
    ∃ W : Submodule K V,
      Invariant ops W ∧ S ⊆ (W : Set V) ∧
      finrank K W = finrank K (observableClosure ops S) := by
  refine ⟨wordSpan ops S, wordSpan_invariant ops S, subset_wordSpan ops S, ?_⟩
  rw [wordSpan_eq_observableClosure ops S]

theorem invariant_finset_coordinate_bound (ops : I → V →ₗ[K] V) (S : Set V)
    (features : Finset V) (W : Submodule K V)
    (hW : Invariant ops W) (hS : S ⊆ (W : Set V))
    (hcoord : W ≤ Submodule.span K (features : Set V)) :
    finrank K (observableClosure ops S) ≤ features.card := by
  rw [← wordSpan_eq_observableClosure ops S]
  have h₁ : finrank K (wordSpan ops S) ≤ finrank K W :=
    least_feasible_rank ops S W hW hS
  have h₂ : finrank K W ≤ finrank K (Submodule.span K (features : Set V)) :=
    Submodule.finrank_mono hcoord
  have h₃ : finrank K (Submodule.span K (features : Set V)) ≤ features.card :=
    finrank_span_finset_le_card (R := K) features
  exact h₁.trans (h₂.trans h₃)

theorem affine_coordinate_bound (ops : I → V →ₗ[K] V) (S : Set V)
    (d : ℕ) (features : Fin (d+1) → V) (W : Submodule K V)
    (hW : Invariant ops W) (hS : S ⊆ (W : Set V))
    (hcoord : W ≤ Submodule.span K (Set.range features)) :
    finrank K (observableClosure ops S) ≤ d + 1 := by
  rw [← wordSpan_eq_observableClosure ops S]
  have h₁ : finrank K (wordSpan ops S) ≤ finrank K W :=
    least_feasible_rank ops S W hW hS
  have h₂ : finrank K W ≤ finrank K (Submodule.span K (Set.range features)) :=
    Submodule.finrank_mono hcoord
  have h₃ : finrank K (Submodule.span K (Set.range features)) ≤
      Fintype.card (Fin (d+1)) :=
    finrank_range_le_card (R := K) features
  simpa only [Fintype.card_fin] using h₁.trans (h₂.trans h₃)

end Rank

#print axioms least_feasible_rank
#print axioms minimum_rank_attained
#print axioms invariant_finset_coordinate_bound
#print axioms affine_coordinate_bound

end UCFH.Wave27
