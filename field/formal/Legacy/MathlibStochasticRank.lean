import MathlibStochasticWords
import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.StochasticRank

open UCFH.StochasticWords

variable {K V I W : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem quotient_observable_rank (A : I → V →ₗ[K] V) (m : Module.Dual K V) :
    FiniteDimensional.finrank K (V ⧸ behaviorKer A m) =
      FiniteDimensional.finrank K (rowSpan A m) := by
  have h₁ := Subspace.finrank_add_finrank_dualCoannihilator_eq (rowSpan A m)
  have h₂ := Submodule.finrank_quotient_add_finrank (behaviorKer A m)
  change FiniteDimensional.finrank K (rowSpan A m) +
    FiniteDimensional.finrank K (behaviorKer A m) = _ at h₁
  omega

theorem exact_summary_ker_le (A : I → V →ₗ[K] V) (m : Module.Dual K V) (code : V →ₗ[K] W)
    (h : ∀ x y, code x = code y → eqWords A m x y) :
    LinearMap.ker code ≤ behaviorKer A m := by
  intro v hv
  have hzero : code v = code 0 := by rw [map_zero]; exact LinearMap.mem_ker.mp hv
  have he := (eqWords_iff_difference A m v 0).mp (h v 0 hzero)
  simpa only [sub_zero] using he

theorem observable_rank_lower (A : I → V →ₗ[K] V) (m : Module.Dual K V) (code : V →ₗ[K] W)
    (h : ∀ x y, code x = code y → eqWords A m x y) :
    FiniteDimensional.finrank K (rowSpan A m) ≤ FiniteDimensional.finrank K W := by
  have hk := Submodule.finrank_mono (exact_summary_ker_le A m code h)
  change FiniteDimensional.finrank K ↥(LinearMap.ker code) ≤ FiniteDimensional.finrank K ↥(behaviorKer A m) at hk
  have hr := Submodule.finrank_le (LinearMap.range code)
  change FiniteDimensional.finrank K ↥(LinearMap.range code) ≤ FiniteDimensional.finrank K W at hr
  have he := LinearMap.finrank_range_add_finrank_ker code
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq (rowSpan A m)
  change FiniteDimensional.finrank K (rowSpan A m) +
    FiniteDimensional.finrank K (behaviorKer A m) = _ at hd
  omega

def massOneEquiv (m : Module.Dual K V) (x₀ : V) (hx : m x₀ = 1) :
    {x : V // m x = 1} ≃ LinearMap.ker m where
  toFun x := ⟨x.val - x₀, LinearMap.mem_ker.mpr
    (by rw [map_sub, x.property, hx, sub_self])⟩
  invFun v := ⟨v.val + x₀, by rw [map_add, LinearMap.mem_ker.mp v.property, hx, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv v := Subtype.ext (add_sub_cancel_right _ _)

theorem mass_ker_finrank (m : Module.Dual K V) (x₀ : V) (hx : m x₀ = 1) :
    FiniteDimensional.finrank K (LinearMap.ker m) + 1 = FiniteDimensional.finrank K V := by
  have hs : Function.Surjective m := by
    intro k
    exact ⟨k • x₀, by rw [map_smul, hx, smul_eq_mul, mul_one]⟩
  have he := LinearMap.finrank_range_add_finrank_ker m
  rw [LinearMap.range_eq_top.mpr hs] at he
  simp at he
  omega

theorem normalized_quotient_affine_rank (A : I → V →ₗ[K] V) (m : Module.Dual K V)
    (x₀ : V) (hx : m x₀ = 1) :
    FiniteDimensional.finrank K (LinearMap.ker (qMass A m)) + 1 =
      FiniteDimensional.finrank K (rowSpan A m) := by
  rw [← quotient_observable_rank A m]
  exact mass_ker_finrank (qMass A m) (encode A m x₀) (by rw [qMass_encode, hx])

#print axioms quotient_observable_rank
#print axioms exact_summary_ker_le
#print axioms observable_rank_lower
#print axioms massOneEquiv
#print axioms normalized_quotient_affine_rank

end UCFH.StochasticRank
