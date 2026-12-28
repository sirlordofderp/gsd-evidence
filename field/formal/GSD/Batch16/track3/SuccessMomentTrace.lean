import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Basic

namespace GSD.B16.SuccessMomentTrace

variable {K : Type*} [Field K]

def rebuild (m : K) (r : Nat → K) : Nat → K
  | 0 => m
  | n+1 => rebuild m r n * r n

theorem rebuild_ratio (M : Nat → K) (h : Nat)
    (nz : ∀ i, i < h → M i ≠ 0) :
    rebuild (M 0) (fun i => M (i+1) / M i) h = M h := by
  induction h with
  | zero => rfl
  | succ n ih =>
    rw [rebuild, ih (fun i hi => nz i (Nat.lt_trans hi (Nat.lt_succ_self n)))]
    rw [mul_comm, div_mul_cancel₀ _ (nz n (Nat.lt_succ_self n))]

theorem ratio_identifies_prefix (M N : Nat → K) (h : Nat) (init : M 0 = N 0)
    (mpos : ∀ i, i < h → M i ≠ 0) (npos : ∀ i, i < h → N i ≠ 0)
    (eqr : ∀ i, i < h → M (i+1) / M i = N (i+1) / N i) : M h = N h := by
  induction h with
  | zero => exact init
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have e := ih (fun i hi => mpos i (Nat.lt_trans hi hn))
      (fun i hi => npos i (Nat.lt_trans hi hn)) (fun i hi => eqr i (Nat.lt_trans hi hn))
    calc
      M (n+1) = M (n+1) / M n * M n := (div_mul_cancel₀ _ (mpos n hn)).symm
      _ = N (n+1) / N n * N n := by rw [eqr n hn, e]
      _ = N (n+1) := div_mul_cancel₀ _ (npos n hn)

end GSD.B16.SuccessMomentTrace
