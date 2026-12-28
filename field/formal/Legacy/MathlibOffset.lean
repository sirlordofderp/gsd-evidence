import MathlibBooleanCube
import MathlibCharacters

open scoped BigOperators

namespace UCFH.Wave56

open UCFH.Wave36

universe u
variable {E : Type u} [AddCommGroup E] [Module ℚ E]

theorem affine_offset_center (n : ℕ)
    (z : Bits n → E) (T : Bits n → E →ₗ[ℚ] E) (b : Bits n → E)
    (exact_update : ∀ h x, z (h + x) = T h (z x) + b h) (h : Bits n) :
    let m := (Fintype.card (Bits n) : ℚ)⁻¹ • ∑ x : Bits n, z x
    b h = m - T h m := by
  let G := Multiplicative (Bits n)
  letI : Fintype G := inferInstanceAs (Fintype (Bits n))
  let N : ℚ := Fintype.card (Bits n)
  let s : E := ∑ x : Bits n, z x
  have hN : N ≠ 0 := by
    have hp : 0 < Fintype.card (Bits n) := Fintype.card_pos
    change (Fintype.card (Bits n) : ℚ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt hp)
  have hreindex :
      (∑ x : Bits n, z (h + x)) = s := by
    let f : G → E := fun x => z (Multiplicative.toAdd x)
    exact Equiv.sum_comp (UCFH.Wave31.shiftLeft (Multiplicative.ofAdd h)) f
  have hsum : s = T h s + N • b h := by
    calc
      s = ∑ x : Bits n, z (h + x) := hreindex.symm
      _ = ∑ x : Bits n, (T h (z x) + b h) :=
        Finset.sum_congr rfl (fun x _ => exact_update h x)
      _ = T h s + N • b h := by
        rw [Finset.sum_add_distrib]
        change (∑ x : Bits n, T h (z x)) + (∑ _x : Bits n, b h) = T h (∑ x : Bits n, z x) + N • b h
        rw [map_sum, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_smul_cast ℚ] <;> rfl
  have scaled := congrArg (fun y : E => N⁻¹ • y) hsum
  have hcenter : N⁻¹ • s = T h (N⁻¹ • s) + b h := by
    simpa only [smul_add, map_smul, smul_smul, inv_mul_cancel hN, one_smul] using scaled
  change b h = N⁻¹ • s - T h (N⁻¹ • s)
  exact (eq_sub_iff_add_eq).2 (by simpa only [add_comm] using hcenter.symm)

#print axioms affine_offset_center

end UCFH.Wave56
