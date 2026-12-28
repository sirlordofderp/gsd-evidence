import Mathlib.Tactic

namespace GSD19.TimedReadCapacity

-- At a fixed new chart, encode every candidate by its earlier cache and its actual
-- q binary answers (use fixed padding after early stops). Restrict to correct guesses.
theorem correct_count_bound {R : Type*} [Fintype R] {L q : ℕ}
    (enc : R → Fin L) (ans : R → (Fin q → Bool)) (guess : Fin L → (Fin q → Bool) → R)
    (S : Finset R) (h : ∀ r ∈ S, guess (enc r) (ans r) = r) :
    S.card ≤ L * 2^q := by
  classical
  let trace : S → Fin L × (Fin q → Bool) := fun r => (enc r.val, ans r.val)
  have inj : Function.Injective trace := by
    intro r t eqtr
    apply Subtype.ext
    have a : enc r.val = enc t.val := congrArg Prod.fst eqtr
    have b : ans r.val = ans t.val := congrArg Prod.snd eqtr
    calc
      r.val = guess (enc r.val) (ans r.val) := (h _ r.property).symm
      _ = guess (enc t.val) (ans t.val) := by rw [a,b]
      _ = t.val := h _ t.property
  simpa [Fintype.card_prod, Fintype.card_fun] using Fintype.card_le_of_injective trace inj

theorem insufficient_budget_misses {m L q : ℕ} (enc : Fin m → Fin L)
    (ans : Fin m → Fin q → Bool) (guess : Fin L → (Fin q → Bool) → Fin m)
    (hcap : L * 2^q < m) : ∃ r, guess (enc r) (ans r) ≠ r := by
  classical
  by_contra! allCorrect
  have h := correct_count_bound enc ans guess Finset.univ (fun r _ => allCorrect r)
  simpa using (not_le_of_gt hcap) (by simpa using h)

end GSD19.TimedReadCapacity
