import MathlibCubeCompleteness
import MathlibCenteredInversion
import MathlibSynthesis
import MathlibBooleanBound

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave55

open UCFH.Wave36 UCFH.Wave33

universe u
variable {E : Type u} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

theorem exact_minimal_cube_rigidity (n : ℕ)
    (z : Bits n → E) (T : Bits n → E →ₗ[ℚ] E) (b : Bits n → E)
    (L : NonzeroParity n → E →ₗ[ℚ] ℚ) (β : NonzeroParity n → ℚ)
    (hupdate : ∀ h x, z (h + x) = T h (z x) + b h)
    (hstrict : ∀ a x, 0 < walsh (dot n a.1) x * (L a (z x) + β a))
    (hmin : finrank ℚ E = 2 ^ n - 1) :
    ∃ (A : (NonzeroParity n → ℚ) ≃ₗ[ℚ] E) (m : E),
      (∀ x, z x = m + A (fun a => walsh (dot n a.1) x)) ∧
      (∀ h (v : NonzeroParity n → ℚ),
        T h (A v) = A (fun a => walsh (dot n a.1) h * v a)) := by
  classical
  let G := Multiplicative (Bits n)
  letI : Fintype G := inferInstanceAs (Fintype (Bits n))
  let χ (a : NonzeroParity n) := walshChar (dot n a.1)
  let f : G → E := fun x => z (Multiplicative.toAdd x)
  let U : G → E →ₗ[ℚ] E := fun h => T (Multiplicative.toAdd h)
  let o : G → E := fun h => b (Multiplicative.toAdd h)
  let N : ℚ := Fintype.card (Bits n)
  let m : E := N⁻¹ • ∑ x : Bits n, z x
  let w : Bits n → E := fun x => z x - m
  let modes (a : NonzeroParity n) := N⁻¹ • UCFH.Wave34.coeff (χ a) f
  have hc : N ≠ 0 := by
    have hp : 0 < Fintype.card (Bits n) := Fintype.card_pos
    change (Fintype.card (Bits n) : ℚ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt hp)
  have hmul : ∀ a, UCFH.Wave31.Multiplicative (χ a) :=
    fun a => walshChar_multiplicative (dot n a.1)
  have hnz : ∀ a g, χ a g ≠ 0 := fun a g => walsh_nonzero (dot n a.1) (Multiplicative.toAdd g)
  have hne : ∀ a d, a ≠ d → ∃ g, χ a g ≠ χ d g := by
    intro a d h
    obtain ⟨x, hx⟩ := distinct_walsh_has_witness (dot n a.1) (dot n d.1)
      (fun e => h (Subtype.ext (dot_injective n e)))
    exact ⟨Multiplicative.ofAdd x, hx⟩
  have hb : ∀ a, (∑ g : G, χ a g) = 0 := by
    intro a
    obtain ⟨x, hx⟩ := distinct_walsh_has_witness (dot n a.1)
      (0 : Bits n →ₗ[ZMod 2] ZMod 2) (dot_nonzero n a)
    have hzero : walsh (0 : Bits n →ₗ[ZMod 2] ZMod 2) x = 1 := by
      simp [walsh, boolSign]
    apply UCFH.Wave31.nontrivial_character_sum_zero (χ a) (hmul a)
      (Multiplicative.ofAdd x)
    change walsh (dot n a.1) x ≠ 1
    rwa [hzero] at hx
  have hU : ∀ h x : G, f (h⁻¹ * x) = U h (f x) + o h := by
    intro h x
    change z (-Multiplicative.toAdd h + Multiplicative.toAdd x) =
      T (Multiplicative.toAdd h) (z (Multiplicative.toAdd x)) + b (Multiplicative.toAdd h)
    rw [boolean_neg_identity]
    exact hupdate _ _
  have heig : ∀ h a, U h (modes a) = χ a h • modes a := by
    intro h a
    change U h (N⁻¹ • UCFH.Wave34.coeff (χ a) f) = χ a h • (N⁻¹ • UCFH.Wave34.coeff (χ a) f)
    rw [map_smul, UCFH.Wave34.affine_fourier_eigen (χ a) f U o
      (hmul a) (hb a) hU h, smul_comm N⁻¹ (χ a h)]
  have hmode : ∀ a, modes a ≠ 0 := by
    intro a
    have hh := UCFH.Wave33Threshold.strict_threshold_coefficient_nonzero
      (χ a) f (L a) (β a) (hb a) (1 : G) (fun g => hstrict a (Multiplicative.toAdd g))
    have hm : UCFH.Wave34.coeff (χ a) f ≠ 0 := hh
    exact smul_ne_zero (inv_ne_zero hc) hm
  have hind : LinearIndependent ℚ modes :=
    UCFH.Wave32.character_eigenvectors_independent U modes χ hmul hnz hne hc heig hmode
  let A := UCFH.Wave54.synthesisEquiv modes hind (hmin.trans (nonzeroParity_card n).symm)
  have hw : (∑ x : Bits n, w x) = 0 := by
    change (∑ x : Bits n, (z x - m)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const]
    simp only [Finset.card_univ, nsmul_eq_smul_cast ℚ]
    change (∑ x : Bits n, z x) - N • (N⁻¹ • ∑ x : Bits n, z x) = 0
    rw [smul_smul, mul_inv_cancel hc, one_smul, sub_self]
  have hmode_center (a : NonzeroParity n) :
      UCFH.Wave52.unsignedCoeff (fun x => walsh (dot n a.1) x) w =
        UCFH.Wave34.coeff (χ a) f := by
    unfold UCFH.Wave52.unsignedCoeff UCFH.Wave34.coeff
    change (∑ x : Bits n, walsh (dot n a.1) x • (z x - m)) = _
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change (∑ g : G, χ a g • f g) - (∑ g : G, χ a g) • m =
      ∑ g : G, χ a g • f g
    rw [hb, zero_smul, sub_zero]
  refine ⟨A, m, ?_, ?_⟩
  · intro x
    have h := UCFH.Wave52.centered_inversion
      (fun a : NonzeroParity n => fun x => walsh (dot n a.1) x)
      w hc (UCFH.Wave53.cube_nonzero_mask_complete n) hw x
    simp only [hmode_center] at h
    have h' : A (fun a => walsh (dot n a.1) x) = z x - m := h
    rw [h', add_comm m, sub_add_cancel]
  · intro h v
    exact UCFH.Wave54.intertwines_on_coordinates modes (T h)
      (fun a => walsh (dot n a.1) h) (heig (Multiplicative.ofAdd h)) v

#print axioms exact_minimal_cube_rigidity

end UCFH.Wave55
