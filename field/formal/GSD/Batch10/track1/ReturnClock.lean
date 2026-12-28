import Mathlib.Tactic

namespace GSD10.ReturnClock

theorem repeat_state {S : Type*} (f : S → S) (s : S) (mu q : Nat)
    (hr : f^[mu+q] s = f^[mu] s) (j : Nat) :
    f^[mu+j*q] s = f^[mu] s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (mu+j*q) q, Function.iterate_add_apply, ih]
    rw [← Function.iterate_add_apply, Nat.add_comm q mu, hr]

theorem unwrapped_drift (δ ε : ℝ) (he : 0 ≤ ε) (bound : 4*ε < 1/2)
    (hδ : |δ| ≤ 2*ε) (K : Nat)
    (obs : ∀ j ≤ K, ∃ k : ℤ, |(j:ℝ)*δ - k| ≤ 2*ε) :
    |(K:ℝ)*δ| ≤ 2*ε := by
  induction K with
  | zero => simp; linarith
  | succ K ih =>
    have hprev := ih (fun j hj => obs j (Nat.le_trans hj (Nat.le_succ K)))
    obtain ⟨k,hk⟩ := obs (K+1) (le_refl _)
    rw [abs_le] at hk hprev hδ ⊢
    push_cast at hk ⊢
    have hlo : (-1:ℝ) < (k:ℝ) := by nlinarith [hk.1,hk.2,hprev.1,hδ.1]
    have hhi : (k:ℝ) < 1 := by nlinarith [hk.1,hk.2,hprev.2,hδ.2]
    have hk0 : k = 0 := by
      have l : (-1:ℤ) < k := by exact_mod_cast hlo
      have u : k < (1:ℤ) := by exact_mod_cast hhi
      omega
    simpa [hk0] using hk

end GSD10.ReturnClock
