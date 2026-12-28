import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.RankStabilization

open FiniteDimensional
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

theorem strict_step_rank {X Y : Submodule K V} (h : X < Y) :
    finrank K X < finrank K Y :=
  Submodule.finrank_lt_finrank_of_lt h

theorem equal_rank_step {X Y : Submodule K V} (hle : X ≤ Y)
    (heq : finrank K X = finrank K Y) : X = Y :=
  FiniteDimensional.eq_of_le_of_finrank_eq hle heq

theorem equality_step (W : ℕ → Submodule K V) (grow : ∀ h, W h ≤ W (h+1)) :
    ∃ h ≤ finrank K V - finrank K (W 0), W h = W (h+1) := by
  let B := finrank K V - finrank K (W 0)
  change ∃ h ≤ B, W h = W (h+1)
  by_contra hbad
  have strict : ∀ h ≤ B, W h < W (h+1) := by
    intro h hb
    apply lt_of_le_of_ne (grow h)
    intro he
    exact hbad ⟨h, hb, he⟩
  have accum : ∀ j ≤ B+1, finrank K (W 0) + j ≤ finrank K (W j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjB : j ≤ B := Nat.le_of_succ_le_succ hj
      have hjB' : j ≤ B+1 := le_trans hjB (Nat.le_succ B)
      have hs := strict_step_rank (strict j hjB)
      exact le_trans (Nat.succ_le_succ (ih hjB')) hs
  have init_le : finrank K (W 0) ≤ finrank K V := Submodule.finrank_le (W 0)
  have total : finrank K (W 0) + B = finrank K V := by
    change finrank K (W 0) + (finrank K V - finrank K (W 0)) = finrank K V
    rw [Nat.add_comm, Nat.sub_add_cancel init_le]
  have impossible : finrank K V + 1 ≤ finrank K V := by
    calc
      finrank K V + 1 = finrank K (W 0) + (B+1) := by rw [← Nat.add_assoc, total]
      _ ≤ finrank K (W (B+1)) := accum (B+1) (le_refl _)
      _ ≤ finrank K V := Submodule.finrank_le (W (B+1))
  exact (Nat.not_succ_le_self _) impossible

theorem fixed_after_equality (W : ℕ → Submodule K V)
    (next : Submodule K V → Submodule K V)
    (step : ∀ h, W (h+1) = next (W h))
    {h : ℕ} (equal : W h = W (h+1)) : ∀ j, W (h+j) = W h := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    change W ((h+j)+1) = W h
    rw [step (h+j), ih, ← step h, ← equal]

theorem closure_stabilizes (W : ℕ → Submodule K V)
    (next : Submodule K V → Submodule K V)
    (grow : ∀ h, W h ≤ W (h+1))
    (step : ∀ h, W (h+1) = next (W h)) :
    ∃ h ≤ finrank K V - finrank K (W 0), ∀ j, W (h+j) = W h := by
  obtain ⟨h, hb, he⟩ := equality_step W grow
  exact ⟨h, hb, fixed_after_equality W next step he⟩

#print axioms strict_step_rank
#print axioms equal_rank_step
#print axioms equality_step
#print axioms fixed_after_equality
#print axioms closure_stabilizes

end UCFH.RankStabilization
