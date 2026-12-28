import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Quotient

namespace UCFH.Migration
open FiniteDimensional

variable {K V S Y : Type*} [Field K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S]
variable [AddCommGroup Y] [Module K Y]

theorem linear_migration_iff (old : V →ₗ[K] S) (new : V →ₗ[K] Y) :
    (∃ d : (V ⧸ LinearMap.ker old) →ₗ[K] Y,
      d.comp (LinearMap.ker old).mkQ = new) ↔
    LinearMap.ker old ≤ LinearMap.ker new := by
  constructor
  · rintro ⟨d, hd⟩ x hx
    have hxq : (LinearMap.ker old).mkQ x = 0 := by
      apply LinearMap.mem_ker.mp
      simpa only [Submodule.ker_mkQ] using hx
    apply LinearMap.mem_ker.mpr
    rw [← hd, LinearMap.comp_apply, hxq, map_zero]
  · intro h
    exact ⟨(LinearMap.ker old).liftQ new h,
      Submodule.liftQ_mkQ (LinearMap.ker old) new h⟩

theorem linear_migration_unique (old : V →ₗ[K] S) (new : V →ₗ[K] Y)
    (d₁ d₂ : (V ⧸ LinearMap.ker old) →ₗ[K] Y)
    (h₁ : d₁.comp (LinearMap.ker old).mkQ = new)
    (h₂ : d₂.comp (LinearMap.ker old).mkQ = new) :
    d₁ = d₂ := by
  apply Submodule.linearMap_qext
  exact h₁.trans h₂.symm

theorem overlap_dimensions [FiniteDimensional K V] (A B : Submodule K V) :
    finrank K (A ⊔ B : Submodule K V) + finrank K (A ⊓ B : Submodule K V) =
      finrank K A + finrank K B :=
  Submodule.finrank_sup_add_finrank_inf_eq A B

-- On the primal space, the old and joint summaries are the indicated quotients.
-- Their increment is the dimension of the distinctions still inside the old kernel.
theorem patch_quotient_dimensions [FiniteDimensional K V] (A B : Submodule K V) :
    finrank K (V ⧸ (A ⊓ B)) =
      finrank K (V ⧸ A) + finrank K (A ⧸ (A ⊓ B).comap A.subtype) := by
  have h₁ := Submodule.finrank_quotient_add_finrank (A ⊓ B)
  have h₂ := Submodule.finrank_quotient_add_finrank A
  have h₃ := Submodule.finrank_quotient_add_finrank ((A ⊓ B).comap A.subtype)
  let E : Submodule K A := (A ⊓ B).comap A.subtype
  have equiv : E ≃ₗ[K] (A ⊓ B : Submodule K V) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  have he : finrank K E = finrank K (A ⊓ B : Submodule K V) := equiv.finrank_eq
  change finrank K (A ⧸ E) + finrank K E = finrank K A at h₃
  rw [he] at h₃
  have hc : finrank K (V ⧸ (A ⊓ B)) + finrank K (A ⊓ B : Submodule K V) =
      (finrank K (V ⧸ A) + finrank K (A ⧸ E)) +
        finrank K (A ⊓ B : Submodule K V) := by
    calc
      _ = finrank K V := h₁
      _ = finrank K (V ⧸ A) + finrank K A := h₂.symm
      _ = _ := by rw [← h₃, Nat.add_assoc]
  exact Nat.add_right_cancel hc

#print axioms linear_migration_iff
#print axioms linear_migration_unique
#print axioms overlap_dimensions
#print axioms patch_quotient_dimensions

end UCFH.Migration
