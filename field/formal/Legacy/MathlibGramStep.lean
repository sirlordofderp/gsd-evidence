import MathlibOrthogonalBessel
import Mathlib.LinearAlgebra.FiniteDimensional

open scoped BigOperators

namespace UCFH.Wave48

open UCFH.Wave40

universe u v
variable {X : Type u} {J : Type v}
variable [Fintype X] [Fintype J] [DecidableEq J]

def euclideanDot (x y : X → ℚ) : ℚ := dot (fun _ => 1) x y

def correction (φ : J → X → ℚ) (x : X → ℚ) : X → ℚ :=
  fun k => projection φ (fun j => euclideanDot x (φ j) / euclideanDot (φ j) (φ j)) k

theorem correction_mem_span (φ : J → X → ℚ) (x : X → ℚ) :
    correction φ x ∈ Submodule.span ℚ (Set.range φ) := by
  have he : correction φ x =
      ∑ j : J, (euclideanDot x (φ j) / euclideanDot (φ j) (φ j)) • φ j := by
    funext k
    simp only [correction, projection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem correction_dot (φ : J → X → ℚ) (x : X → ℚ)
    (npos : ∀ j, 0 < euclideanDot (φ j) (φ j))
    (ortho : ∀ i j, i ≠ j → euclideanDot (φ i) (φ j) = 0) (i : J) :
    euclideanDot (correction φ x) (φ i) = euclideanDot x (φ i) := by
  let c : J → ℚ := fun j => euclideanDot x (φ j) / euclideanDot (φ j) (φ j)
  change dot (fun _ => 1) (projection φ c) (φ i) = _
  rw [dot_symmetric (fun _ => 1) (projection φ c) (φ i), dot_projection, Finset.sum_eq_single i]
  · change (euclideanDot x (φ i) / euclideanDot (φ i) (φ i)) *
        euclideanDot (φ i) (φ i) = euclideanDot x (φ i)
    exact div_mul_cancel₀ (euclideanDot x (φ i)) (ne_of_gt (npos i))
  · intro j _ hj
    change c j * euclideanDot (φ i) (φ j) = 0
    rw [ortho i j (Ne.symm hj), mul_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim

theorem residual_orthogonal (φ : J → X → ℚ) (x : X → ℚ)
    (npos : ∀ j, 0 < euclideanDot (φ j) (φ j))
    (ortho : ∀ i j, i ≠ j → euclideanDot (φ i) (φ j) = 0) (i : J) :
    euclideanDot (x - correction φ x) (φ i) = 0 := by
  have h :
      euclideanDot (x - correction φ x) (φ i) =
        euclideanDot x (φ i) - euclideanDot (correction φ x) (φ i) := by
    simp only [euclideanDot, dot, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h, correction_dot φ x npos ortho i, sub_self]

theorem residual_not_mem_span (φ : J → X → ℚ) (x : X → ℚ)
    (independentNext : x ∉ Submodule.span ℚ (Set.range φ)) :
    x - correction φ x ∉ Submodule.span ℚ (Set.range φ) := by
  intro h
  apply independentNext
  have hadd := Submodule.add_mem _ h (correction_mem_span φ x)
  simpa only [sub_add_cancel] using hadd

theorem residual_nonzero (φ : J → X → ℚ) (x : X → ℚ)
    (independentNext : x ∉ Submodule.span ℚ (Set.range φ)) :
    x - correction φ x ≠ 0 := by
  intro h
  apply residual_not_mem_span φ x independentNext
  rw [h]
  exact Submodule.zero_mem _

theorem residual_span (φ : J → X → ℚ) (x : X → ℚ) :
    Submodule.span ℚ (insert (x - correction φ x) (Set.range φ)) =
      Submodule.span ℚ (insert x (Set.range φ)) := by
  have hin (y : X → ℚ) : Submodule.span ℚ (Set.range φ) ≤
      Submodule.span ℚ (insert y (Set.range φ)) :=
    Submodule.span_mono (fun _ h => Set.mem_insert_of_mem _ h)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with h | h
    · subst y
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (hin x (correction_mem_span φ x))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ h)
  · apply Submodule.span_le.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with h | h
    · subst y
      have h₁ : x - correction φ x ∈
          Submodule.span ℚ (insert (x - correction φ x) (Set.range φ)) :=
        Submodule.subset_span (Set.mem_insert _ _)
      have h₂ := hin (x - correction φ x) (correction_mem_span φ x)
      have h₃ := Submodule.add_mem _ h₁ h₂
      simpa only [sub_add_cancel] using h₃
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ h)

#print axioms correction_mem_span
#print axioms residual_orthogonal
#print axioms residual_nonzero
#print axioms residual_span

end UCFH.Wave48
