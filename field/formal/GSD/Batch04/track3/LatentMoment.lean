import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/- Ω100 C98/G1. These are mass coefficients for the specified two-atom
equiprobable mixture. To interpret as probabilities one also requires
p, p-a, p+a in [0,1] and conditionally iid draws at each fixed rate. -/
namespace CSC.Stem98
noncomputable def succMass (p a : ℝ) (n : ℕ) : ℝ :=
  ((p+a)^n + (p-a)^n) / 2

theorem one_agrees (p a : ℝ) : succMass p a 1 = p := by
  unfold succMass; ring

theorem two_gap (p a : ℝ) : succMass p a 2 - p^2 = a^2 := by
  unfold succMass; ring

/-- Determinant for the principal block indexed by zero and one successes. -/
theorem determinant (p a : ℝ) :
    succMass p a 0 * succMass p a 2 - succMass p a 1 ^ 2 = a^2 := by
  unfold succMass; ring

theorem det_ne_zero_iff (p a : ℝ) :
    succMass p a 0 * succMass p a 2 - succMass p a 1 ^ 2 ≠ 0 ↔ a ≠ 0 := by
  rw [determinant]; exact pow_ne_zero_iff (by decide)

/-- Explicit rank-at-most-two decomposition of the entire success-Hankel array.
The two atoms need not be distinguishable on a one-step observation. -/
theorem rank_two_witness (p a : ℝ) :
    ∃ u v w z : ℕ → ℝ, ∀ i j,
      succMass p a (i+j) = u i * v j + w i * z j := by
  refine ⟨fun i => (p+a)^i / 2, fun j => (p+a)^j,
    fun i => (p-a)^i / 2, fun j => (p-a)^j, ?_⟩
  intro i j
  simp only [succMass, pow_add]
  ring

theorem no_rank_one (p a : ℝ) (h : a ≠ 0) :
    ¬ ∃ u v : ℕ → ℝ, ∀ i j, succMass p a (i+j) = u i * v j := by
  rintro ⟨u,v,hf⟩
  have h00 : succMass p a 0 = u 0 * v 0 := hf 0 0
  have h01 : succMass p a 1 = u 0 * v 1 := hf 0 1
  have h10 : succMass p a 1 = u 1 * v 0 := hf 1 0
  have h11 : succMass p a 2 = u 1 * v 1 := hf 1 1
  apply (det_ne_zero_iff p a).2 h
  calc
    _ = (u 0 * v 0)*(u 1 * v 1) - (u 0 * v 1)*(u 1 * v 0) := by
      rw [h00, h11, pow_two]
      exact congrArg (fun t => (u 0 * v 0) * (u 1 * v 1) - t) (congrArg₂ (· * ·) h01 h10)
    _ = 0 := by ring

end CSC.Stem98
#print axioms CSC.Stem98.one_agrees
#print axioms CSC.Stem98.two_gap
#print axioms CSC.Stem98.determinant
#print axioms CSC.Stem98.det_ne_zero_iff
#print axioms CSC.Stem98.rank_two_witness
#print axioms CSC.Stem98.no_rank_one
