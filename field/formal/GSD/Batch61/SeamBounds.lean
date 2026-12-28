import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
namespace Review.Seam
open Real FiniteDimensional
open scoped RealInnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem interval (c : ℝ) (u v : X) :
    |c + ⟪u,v⟫ - c| ≤ ‖u‖*‖v‖ := by
  rw [add_sub_cancel_left]
  exact abs_real_inner_le_norm _ _

theorem attainable (a b z : ℝ) (ha : 0 < a) (_hb : 0 < b) (h : |z| ≤ a*b) :
    ∃ x y : ℝ, x^2+y^2=b^2 ∧ a*x=z := by
  have k := abs_le.mp h
  have e : 0 ≤ b^2-(z/a)^2 := by
    have hx : z/a ≤ b := (div_le_iff ha).mpr (by linarith)
    have hy : -b ≤ z/a := (le_div_iff ha).mpr (by linarith)
    nlinarith
  exact ⟨z/a,√(b^2-(z/a)^2),by rw [sq_sqrt e]; ring,mul_div_cancel₀ z ha.ne'⟩

theorem fixed (T : X → X) (iso : ∀ u v, ⟪T u,T v⟫ = ⟪u,v⟫)
    (u v : X) (h : T u = u ∨ T v = v) : ⟪u,T v⟫ = ⟪u,v⟫ := by
  rcases h with h|h
  · simpa only [h] using iso u v
  · rw [h]

theorem cycle_false (x y z : X) (p : ⟪x,x⟫=1) (q : ⟪y,y⟫=1) (_r : ⟪z,z⟫=1)
    (a : ⟪x,y⟫=1) (b : ⟪y,z⟫=1) (c : ⟪x,z⟫= -1) : False := by
  have f : x=y := by
    apply sub_eq_zero.mp
    suffices u : ⟪x-y,x-y⟫ = 0 from inner_self_eq_zero.mp u
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x y,p,q,a]
    norm_num
  rw [f,b] at c
  norm_num at c

theorem plug_in (p q u v : X) (η : ℝ) (a : ‖u‖ ≤ η) (b : ‖v‖ ≤ η) :
    |⟪p+u,q+v⟫-⟪p,q⟫| ≤ η*(‖p‖+‖q‖)+η^2 := by
  have h := le_trans (norm_nonneg u) a
  have x := abs_le.mp (abs_real_inner_le_norm p v)
  have y := abs_le.mp (abs_real_inner_le_norm u q)
  have z := abs_le.mp (abs_real_inner_le_norm u v)
  have r := mul_le_mul a b (norm_nonneg v) h
  have s := mul_le_mul_of_nonneg_left b (norm_nonneg p)
  have t := mul_le_mul_of_nonneg_right a (norm_nonneg q)
  rw [inner_add_left,inner_add_right,inner_add_right]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem seam_count (m n k : ℕ)
    (probe : (Fin m × Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (h : Function.Injective probe) :
    m*n ≤ k := by
  simpa using LinearMap.finrank_le_finrank_of_injective h

#print axioms interval
#print axioms attainable
#print axioms fixed
#print axioms cycle_false
#print axioms plug_in
#print axioms seam_count
end Review.Seam
