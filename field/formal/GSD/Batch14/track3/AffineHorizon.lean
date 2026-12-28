import Mathlib.Algebra.Polynomial.RingDivision

namespace GSD.B14.Development.Horizon
open Polynomial

/-- One step is an event likelihood and an affine state update; order is temporal. -/
noncomputable def pull {K : Type*} [Field K] (p : Polynomial K) :
    List (Polynomial K × Polynomial K) → Polynomial K
  | [] => p
  | (w, a) :: t => w * (pull p t).comp a

theorem branch_degree {K : Type*} [Field K] (p : Polynomial K) (ell : ℕ)
    (t : List (Polynomial K × Polynomial K))
    (ht : ∀ s ∈ t, s.1.natDegree ≤ ell ∧ s.2.natDegree ≤ 1) :
    (pull p t).natDegree ≤ p.natDegree + t.length * ell := by
  induction t with
  | nil => simp [pull]
  | cons s t ih =>
    obtain ⟨w,a⟩ := s
    obtain ⟨hw,ha⟩ := ht (w,a) (by simp)
    have hrest := ih (fun z hz => ht z (List.mem_cons_of_mem _ hz))
    have hcomp : ((pull p t).comp a).natDegree ≤ (pull p t).natDegree := by
      apply natDegree_comp_le.trans
      simpa using Nat.mul_le_mul_left (pull p t).natDegree ha
    simp only [pull, List.length_cons, Nat.succ_mul]
    have H := natDegree_mul_le (p := w) (q := (pull p t).comp a)
    change w.natDegree ≤ ell at hw
    omega

theorem monomial_branch {K : Type*} [Field K] (d ell h : ℕ) :
    pull (X ^ d : Polynomial K) (List.replicate h (X ^ ell, X)) = X ^ (d + h * ell) := by
  induction h with
  | zero => simp [pull]
  | succ h ih =>
    simp only [List.replicate_succ, pull, ih, comp_X, Nat.succ_mul]
    rw [← pow_add]
    congr 1
    omega

end GSD.B14.Development.Horizon
