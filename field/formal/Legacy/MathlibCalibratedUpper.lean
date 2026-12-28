import MathlibCalibratedEnergy

open scoped BigOperators

namespace UCFH.Wave61

open UCFH.Wave40 UCFH.Wave41 UCFH.Wave45 UCFH.Wave59

universe u v
variable {G : Type u} {I : Type v}
variable [Group G] [Fintype G] [Fintype I]

def calibratedCode (χ : I → G → ℚ) (γ Λ : I → ℚ) (g : G) (i : I) : ℚ :=
  (γ i / Λ i) * χ i g

def signStep (χ : I → G → ℚ) (h : G) : (I → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun := fun z i => χ i h * z i
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply, mul_add]
  map_smul' := by
    intro c x
    funext i
    change χ i h * (c * x i) = c * (χ i h * x i)
    ring

theorem calibrated_update (χ : I → G → ℚ) (γ Λ : I → ℚ)
    (hmul : ∀ i, UCFH.Wave31.Multiplicative (χ i)) (h g : G) :
    calibratedCode χ γ Λ (h * g) = signStep χ h (calibratedCode χ γ Λ g) := by
  funext i
  change (γ i / Λ i) * χ i (h * g) = χ i h * ((γ i / Λ i) * χ i g)
  rw [hmul i]
  ring

theorem calibrated_signed_score (χ : I → G → ℚ) (γ Λ : I → ℚ)
    (hsq : ∀ i g, χ i g * χ i g = 1) (hΛ : ∀ i, Λ i ≠ 0) (g : G) (i : I) :
    χ i g * (Λ i * calibratedCode χ γ Λ g i) = γ i := by
  have hv : (γ i / Λ i) * Λ i = γ i := div_mul_cancel₀ (γ i) (hΛ i)
  unfold calibratedCode
  calc
    _ = ((γ i / Λ i) * Λ i) * (χ i g * χ i g) := by ring
    _ = _ := by rw [hsq, hv, mul_one]

theorem uniform_sum_one : (∑ g : G, uniform g) = 1 := by
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have hc : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  unfold uniform
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, inv_mul_cancel hc]

theorem calibrated_energy_exact (χ : I → G → ℚ) (γ Λ : I → ℚ)
    (hsq : ∀ i g, χ i g * χ i g = 1) :
    codeEnergy (calibratedCode χ γ Λ) = ∑ i : I, (γ i)^2 / (Λ i)^2 := by
  unfold codeEnergy
  apply Finset.sum_congr rfl
  intro i _
  calc
    dot uniform (fun g => calibratedCode χ γ Λ g i) (fun g => calibratedCode χ γ Λ g i) =
        ∑ g : G, uniform g * ((γ i / Λ i)^2 * (χ i g * χ i g)) := by
      unfold dot calibratedCode
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = (γ i)^2 / (Λ i)^2 := by
      simp only [hsq, mul_one, ← Finset.sum_mul, uniform_sum_one, one_mul, div_pow]

theorem calibrated_coordinate_reader_norm_square [DecidableEq I] (Λ : I → ℚ) (i : I) :
    (∑ j : I, (if i = j then Λ i else 0)^2) = (Λ i)^2 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact (h (Finset.mem_univ i)).elim

theorem calibrated_reader_mean [DecidableEq I] (χ : I → G → ℚ) (γ Λ : I → ℚ)
    (hsq : ∀ i g, χ i g * χ i g = 1) (hΛ : ∀ i, Λ i ≠ 0) (i : I) :
    scoreMean (χ i) (calibratedCode χ γ Λ) (fun j => if i = j then Λ i else 0) 0 = γ i := by
  have hs (g : G) :
      (∑ j : I, (if i = j then Λ i else 0) * calibratedCode χ γ Λ g j) =
        Λ i * calibratedCode χ γ Λ g i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  unfold scoreMean
  simp only [hs, add_zero, calibrated_signed_score χ γ Λ hsq hΛ]
  have h : (Fintype.card G : ℚ)⁻¹ * (∑ _g : G, γ i) =
      (∑ g : G, uniform g) * γ i := by
    rw [Finset.mul_sum, Finset.sum_mul]
    rfl
  rw [h, uniform_sum_one, one_mul]

#print axioms calibrated_reader_mean
#print axioms calibrated_update
#print axioms calibrated_signed_score
#print axioms calibrated_energy_exact
#print axioms calibrated_coordinate_reader_norm_square

end UCFH.Wave61
