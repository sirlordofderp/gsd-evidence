import Mathlib.Data.Matrix.Rank
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

open scoped BigOperators ComplexConjugate
open Complex Matrix Finset

namespace GSD.B25.FourierAtomRank

noncomputable def momentMatrix {m n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ∑ a, (w a : ℂ) * z a ^ ((j.val : ℤ) - (i.val : ℤ))

/-- Toeplitz moment matrix of unit-circle nodes factors through the atom index. -/
theorem factorization {m n : ℕ} {z : Fin n → ℂ} (hz : ∀ a, ‖z a‖ = 1)
    (w : Fin n → ℝ) : momentMatrix (m:=m) z w =
      (Matrix.of fun (i : Fin m) (a : Fin n) => (w a : ℂ) * conj (z a ^ i.val)) *
      (Matrix.of fun (a : Fin n) (j : Fin m) => z a ^ j.val) := by
  ext i j
  simp only [momentMatrix, Matrix.mul_apply, Matrix.of_apply]
  apply sum_congr rfl
  intro a _
  have hza : z a ≠ 0 := by
    intro he; simpa [he] using hz a
  have hx : z a ^ i.val ≠ 0 := pow_ne_zero _ hza
  have hn : ‖z a ^ i.val‖ = 1 := by rw [norm_pow, hz]; simp
  have hconj : conj (z a ^ i.val) = (z a ^ i.val)⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ hx).1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  rw [zpow_sub₀ hza, zpow_natCast, zpow_natCast, hconj]
  ring

theorem atom_count_lower {m n : ℕ} {z : Fin n → ℂ} (hz : ∀ a, ‖z a‖ = 1)
    (w : Fin n → ℝ) : (momentMatrix (m:=m) z w).rank ≤ n := by
  rw [factorization hz]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Uniform primitive-root nodes give the identity on as many harmonics (including
the zeroth) as there are nodes. The zeroth weighted moment is exactly one. -/
theorem uniform_roots_identity {N : ℕ} (hN : 0 < N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) :
    momentMatrix (m:=N) (fun a : Fin N => ζ ^ a.val) (fun _ => 1/(N : ℝ)) = 1 := by
  ext i j
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [momentMatrix, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Matrix.one_apply]
  by_cases hi : i = j
  · subst j
    simp [hNc]
  · rw [if_neg hi, ← Finset.mul_sum]
    let d : ℤ := (j.val : ℤ) - (i.val : ℤ)
    change (1/(N : ℂ)) * (∑ a : Fin N, (ζ ^ a.val)^d) = 0
    have hdabs : |d| < (N : ℤ) := by
      have hij : (i.val : ℤ) < N := by exact_mod_cast i.isLt
      have hjj : (j.val : ℤ) < N := by exact_mod_cast j.isLt
      exact abs_lt.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
    have hd : ζ^d ≠ 1 := by
      intro h
      have he := Int.eq_zero_of_abs_lt_dvd ((hζ.zpow_eq_one_iff_dvd d).mp h) hdabs
      apply hi
      apply Fin.ext
      exact_mod_cast (sub_eq_zero.mp he).symm
    have hp : (ζ^d)^N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hv (a : Fin N) : (ζ ^ a.val)^d = (ζ^d)^a.val := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    simp_rw [hv]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hd, hp, sub_self, zero_div, mul_zero]

theorem sharp_rank_example (N : ℕ) (hN : 0 < N) :
    ∃ (z : Fin N → ℂ) (w : Fin N → ℝ), (∀ a, ‖z a‖ = 1) ∧
      (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧ (momentMatrix (m:=N) z w).rank = N := by
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨fun a => ζ^a.val, fun _ => 1/(N:ℝ), ?_, ?_, ?_, ?_⟩
  · intro a; simp [norm_pow, hζ.norm'_eq_one hN.ne']
  · intro _
    exact one_div_pos.mpr (by exact_mod_cast hN)
  · simp [hNr]
  · rw [uniform_roots_identity hN hζ]; simp

end GSD.B25.FourierAtomRank
