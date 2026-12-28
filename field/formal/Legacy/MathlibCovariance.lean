import MathlibBessel

open scoped BigOperators

namespace UCFH.Wave62

open UCFH.Wave40

universe u v w
variable {G : Type u} {I : Type v} {K : Type w}
variable [Fintype G] [Fintype I] [DecidableEq I]

def mixed (χ : I → G → ℚ) (A : K → I → ℚ) (g : G) (k : K) : ℚ :=
  projection χ (A k) g

theorem mixing_second_moment (p : G → ℚ) (χ : I → G → ℚ) (A : K → I → ℚ)
    (orth : ∀ i j, dot p (χ i) (χ j) = if i = j then 1 else 0) (k l : K) :
    dot p (fun g => mixed χ A g k) (fun g => mixed χ A g l) =
      ∑ i : I, A k i * A l i := by
  change dot p (projection χ (A k)) (projection χ (A l)) = _
  rw [dot_projection]
  apply Finset.sum_congr rfl
  intro i _
  have h : dot p (projection χ (A k)) (χ i) = A k i := by
    rw [dot_symmetric p (projection χ (A k)) (χ i), dot_projection]
    simp only [orth]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [h, mul_comm]

theorem mixing_mean_zero (p : G → ℚ) (χ : I → G → ℚ) (A : K → I → ℚ)
    (bal : ∀ i, dot p (fun _ => 1) (χ i) = 0) (k : K) :
    dot p (fun _ => 1) (fun g => mixed χ A g k) = 0 := by
  change dot p (fun _ => 1) (projection χ (A k)) = 0
  rw [dot_projection]
  simp [bal]

#print axioms mixing_second_moment
#print axioms mixing_mean_zero

end UCFH.Wave62
