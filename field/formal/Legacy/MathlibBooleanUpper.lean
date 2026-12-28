import MathlibBooleanBound
import Mathlib.LinearAlgebra.Dimension.Constructions
open UCFH.Wave33
open Module FiniteDimensional

namespace UCFH.BooleanUpper
universe u w
variable {V : Type u} {I : Type w}
variable [AddCommGroup V] [Module (ZMod 2) V]

def signEncoding (ell : I → V →ₗ[ZMod 2] ZMod 2) (x : V) : I → ℚ :=
  fun i => walsh (ell i) x

def signAction (ell : I → V →ₗ[ZMod 2] ZMod 2) (h : V) : (I → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun y i := walsh (ell i) (-h) * y i
  map_add' y z := by
    funext i
    exact mul_add _ _ _
  map_smul' r y := by
    funext i
    change walsh (ell i) (-h) * (r * y i) = r * (walsh (ell i) (-h) * y i)
    rw [mul_left_comm]

def signReadout (i : I) : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun y := y i
  map_add' y z := rfl
  map_smul' r y := rfl

theorem sign_encoding_equivariant (ell : I → V →ₗ[ZMod 2] ZMod 2) (h x : V) :
    signEncoding ell (-h + x) = signAction ell h (signEncoding ell x) + 0 := by
  rw [add_zero]
  funext i
  exact walsh_add (ell i) (-h) x

theorem sign_readout_strict (ell : I → V →ₗ[ZMod 2] ZMod 2) (i : I) (x : V) :
    0 < walsh (ell i) x * (signReadout i (signEncoding ell x) + 0) := by
  change 0 < walsh (ell i) x * (walsh (ell i) x + 0)
  rw [add_zero]
  unfold walsh
  rcases zmod_two_cases (ell i x) with h | h <;> simp [h, boolSign]

theorem exact_coordinate_floor_attained [Fintype I] [Fintype (Multiplicative V)]
    (ell : I → V →ₗ[ZMod 2] ZMod 2) :
    ∃ (z : V → (I → ℚ)) (T : V → (I → ℚ) →ₗ[ℚ] (I → ℚ))
      (read : I → (I → ℚ) →ₗ[ℚ] ℚ),
      (∀ h x, z (-h+x) = T h (z x) + 0) ∧
      (∀ i x, 0 < walsh (ell i) x * (read i (z x) + 0)) ∧
      finrank ℚ (I → ℚ) = Fintype.card I := by
  exact ⟨signEncoding ell, signAction ell, signReadout,
    sign_encoding_equivariant ell, sign_readout_strict ell,
    FiniteDimensional.finrank_fintype_fun_eq_card ℚ⟩

#print axioms sign_encoding_equivariant
#print axioms sign_readout_strict
#print axioms exact_coordinate_floor_attained
end UCFH.BooleanUpper
