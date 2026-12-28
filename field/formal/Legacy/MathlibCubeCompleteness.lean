import MathlibBooleanCube
import MathlibProductBessel

open scoped BigOperators

namespace UCFH.Wave53

open UCFH.Wave36
open UCFH.Wave33

theorem cube_dot_swap (n : ℕ) (a x : Bits n) : dot n a x = dot n x a := by
  change (∑ i : Fin n, a i * x i) = ∑ i : Fin n, x i * a i
  exact Finset.sum_congr rfl (fun i _ => mul_comm (a i) (x i))

theorem cube_walsh_swap (n : ℕ) (a x : Bits n) : walsh (dot n a) x = walsh (dot n x) a := by
  unfold walsh
  rw [cube_dot_swap]

theorem cube_all_mask_complete (n : ℕ) (x y : Bits n) :
    (∑ a : Bits n, walsh (dot n a) x * walsh (dot n a) y) =
      if x = y then (Fintype.card (Bits n) : ℚ) else 0 := by
  classical
  letI : Fintype (Multiplicative (Bits n)) := inferInstanceAs (Fintype (Bits n))
  let χ (a : Bits n) := walshChar (dot n a)
  have hd : ∀ i j : Bits n, i ≠ j → ∃ g, χ i g ≠ χ j g := by
    intro i j hij
    obtain ⟨g, hg⟩ := distinct_walsh_has_witness (dot n i) (dot n j)
      (fun h => hij (dot_injective n h))
    exact ⟨Multiplicative.ofAdd g, hg⟩
  have hs : ∀ i g, χ i g * χ i g = 1 := by
    intro i g
    exact UCFH.Wave41.boolean_sign_square (dot n i (Multiplicative.toAdd g))
  have hh := UCFH.Wave41.sign_orthogonality χ
    (fun i => walshChar_multiplicative (dot n i)) hs hd x y
  let N : ℚ := Fintype.card (Bits n)
  have hn : N ≠ 0 := by
    have hp : 0 < Fintype.card (Bits n) := Fintype.card_pos
    change (Fintype.card (Bits n) : ℚ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt hp)
  have hm : N⁻¹ * (∑ a : Bits n, walsh (dot n a) x * walsh (dot n a) y) =
      if x = y then 1 else 0 := by
    rw [Finset.mul_sum]
    rw [← hh]
    unfold UCFH.Wave40.dot UCFH.Wave41.uniform
    apply Finset.sum_congr rfl
    intro a _
    change N⁻¹ * (walsh (dot n a) x * walsh (dot n a) y) =
      N⁻¹ * walsh (dot n x) a * walsh (dot n y) a
    rw [cube_walsh_swap n a x, cube_walsh_swap n a y, mul_assoc]
  change _ = if x = y then N else 0
  apply mul_left_cancel₀ (inv_ne_zero hn)
  rw [hm]
  by_cases hxy : x = y <;> simp [hxy, hn]

theorem cube_nonzero_mask_complete (n : ℕ) (x y : Bits n) :
    (∑ a : NonzeroParity n, walsh (dot n a.1) x * walsh (dot n a.1) y) =
      (if x = y then (Fintype.card (Bits n) : ℚ) else 0) - 1 := by
  classical
  let f : Bits n → ℚ := fun a => walsh (dot n a) x * walsh (dot n a) y
  let s : Finset (Bits n) := Finset.univ.erase 0
  have hs : (∑ a ∈ s, f a) = ∑ a : NonzeroParity n, f a.1 :=
    Finset.sum_subtype s (fun a => by simp [s]) f
  have hz (t : Bits n) : walsh (dot n 0) t = 1 := by
    have h : dot n 0 t = 0 := by
      change (∑ i : Fin n, (0 : ZMod 2) * t i) = 0
      simp
    simp [walsh, h, boolSign]
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : Bits n))
  change ((∑ a ∈ s, f a) + f 0) = ∑ a : Bits n, f a at h
  change (∑ a : NonzeroParity n, f a.1) =
    (if x = y then (Fintype.card (Bits n) : ℚ) else 0) - 1
  rw [← hs, ← cube_all_mask_complete]
  have hz' : f 0 = 1 := by simp [f, hz]
  change (∑ a ∈ s, f a) = (∑ a : Bits n, f a) - 1
  linarith only [h, hz']

#print axioms cube_all_mask_complete
#print axioms cube_nonzero_mask_complete

end UCFH.Wave53
