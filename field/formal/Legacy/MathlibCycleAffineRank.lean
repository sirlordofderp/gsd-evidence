import MathlibCycleNonnegativeRank

namespace UCFH.Wave78

open UCFH.Wave77

def signedRead (s t : ℚ) (j : Fin 4) : ℚ :=
  if j = 0 then s else if j = 1 then t else if j = 2 then 1/2 - s else 1/2 - t

theorem cycle_two_coordinates (i j : Fin 4) :
    signedRead (cycleChannel i 0) (cycleChannel i 1) j = cycleChannel i j := by
  fin_cases i <;> fin_cases j <;> norm_num [signedRead, cycleChannel, Fin.ext_iff, Fin.val_add]

theorem scalar_affine_dependent (x y : Fin 3 → ℚ) (b₀ b₁ d₀ d₁ : ℚ)
    (τ : Fin 3 → ℚ) (hx : ∀ i, x i = b₀ + τ i * d₀) (hy : ∀ i, y i = b₁ + τ i * d₁) :
    (x 0 - x 1) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 1) = 0 := by
  simp only [hx, hy]
  ring

theorem cycle_no_one_coordinate :
    ¬ ∃ (τ : Fin 4 → ℚ) (bias direction : Fin 4 → ℚ),
      ∀ i j, cycleChannel i j = bias j + τ i * direction j := by
  rintro ⟨τ, bias, direction, h⟩
  let ix : Fin 3 → Fin 4 := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  have hh := scalar_affine_dependent
    (fun i => cycleChannel (ix i) 0) (fun i => cycleChannel (ix i) 1)
    (bias 0) (bias 1) (direction 0) (direction 1) (fun i => τ (ix i))
    (fun i => h (ix i) 0) (fun i => h (ix i) 1)
  have hd :
      (cycleChannel (ix 0) 0 - cycleChannel (ix 1) 0) *
        (cycleChannel (ix 1) 1 - cycleChannel (ix 2) 1) -
       (cycleChannel (ix 1) 0 - cycleChannel (ix 2) 0) *
        (cycleChannel (ix 0) 1 - cycleChannel (ix 1) 1) = (1/4 : ℚ) := by
    norm_num [ix, cycleChannel, Fin.ext_iff, Fin.val_add]
  exact (by norm_num : (1/4 : ℚ) ≠ 0) (hd.symm.trans hh)

#print axioms cycle_two_coordinates
#print axioms cycle_no_one_coordinate

end UCFH.Wave78
