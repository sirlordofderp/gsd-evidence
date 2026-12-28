import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace GSD.B14.Development.Rigidity
open Polynomial

/-- The top monomial alone tests whether multiplication by an already-polynomial
event likelihood preserves the entire degree-d window. -/
theorem constant_of_top_preserved {K : Type*} [Field K] (L : Polynomial K) (d : ℕ)
    (h : (L * X ^ d).natDegree ≤ d) : L = C (L.coeff 0) := by
  by_cases hz : L = 0
  · simp [hz]
  · rw [natDegree_mul hz (pow_ne_zero d X_ne_zero), natDegree_X_pow] at h
    apply eq_C_of_natDegree_le_zero
    omega

theorem likelihood_window_iff_constant {K : Type*} [Field K] (L : Polynomial K) (d : ℕ) :
    (∀ p : Polynomial K, p.natDegree ≤ d → (L * p).natDegree ≤ d) ↔ ∃ c : K, L = C c := by
  constructor
  · intro h
    exact ⟨L.coeff 0, constant_of_top_preserved L d (h _ (by simp))⟩
  · rintro ⟨c,rfl⟩ p hp
    exact (natDegree_mul_le.trans (by simpa using hp))

/-- Two symmetric rational laws cited in the original control. -/
def twoPoint (k : ℕ) : ℚ := ((-1/2 : ℚ)^k + (1/2 : ℚ)^k) / 2
def threePoint (k : ℕ) : ℚ := (3/4 : ℚ)*0^k + ((-1 : ℚ)^k + 1^k) / 8

/-- Equal moments of degrees 0,1,2, but distinct updated second moments for
the likelihood x² (same nonzero mass 1/4 under either prior). -/
theorem moment_collision :
    (∀ i : Fin 3, twoPoint i.val = threePoint i.val) ∧
    twoPoint 2 = 1/4 ∧ threePoint 2 = 1/4 ∧
    twoPoint 4 / twoPoint 2 = 1/4 ∧ threePoint 4 / threePoint 2 = 1 := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [twoPoint, threePoint]
  · norm_num [twoPoint, threePoint]

end GSD.B14.Development.Rigidity
