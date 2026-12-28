import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace UCFH.ConditionalChoice

universe u v
variable {S : Type u} {C : Type v}

def follow (next : S → C → S) (s : S) : List C → S
  | [] => s
  | c :: cs => follow next (next s c) cs

-- pot is an unnormalized integer count. The branching sum can discard mass but
-- must never exceed the parent's budget.
theorem one_choice (choices : Finset C) (next : S → C → S)
    (pot : ℕ → S → ℕ)
    (branch : ∀ j s, (∑ c ∈ choices, pot j (next s c)) ≤ pot (j+1) s)
    (j : ℕ) (s : S) (budget : pot (j+1) s < choices.card^(j+1)) :
    ∃ c ∈ choices, pot j (next s c) < choices.card^j := by
  by_contra bad
  have hl : (∑ _c ∈ choices, choices.card^j) ≤
      (∑ c ∈ choices, pot j (next s c)) := by
    apply Finset.sum_le_sum
    intro c hc
    apply le_of_not_gt
    intro h
    exact bad ⟨c, hc, h⟩
  have hconst : (∑ _c ∈ choices, choices.card^j) = choices.card^(j+1) := by
    simp [pow_succ, Nat.mul_comm]
  rw [hconst] at hl
  exact (not_lt_of_ge (le_trans hl (branch j s))) budget

theorem eliminate_bad_count (choices : Finset C) (next : S → C → S)
    (pot : ℕ → S → ℕ)
    (branch : ∀ j s, (∑ c ∈ choices, pot j (next s c)) ≤ pot (j+1) s)
    (j : ℕ) (s : S) (budget : pot j s < choices.card^j) :
    ∃ word : List C, word.length = j ∧
      (∀ c ∈ word, c ∈ choices) ∧ pot 0 (follow next s word) = 0 := by
  induction j generalizing s with
  | zero =>
    refine ⟨[], rfl, ?_, ?_⟩
    · intro c hc
      simp at hc
    · change pot 0 s = 0
      simpa using budget
  | succ j ih =>
    obtain ⟨c, hc, hb⟩ := one_choice choices next pot branch j s budget
    obtain ⟨cs, hlen, hmem, hz⟩ := ih (next s c) hb
    refine ⟨c :: cs, ?_, ?_, hz⟩
    · simp [hlen]
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        exact hc
      · exact hmem x hx

#print axioms one_choice
#print axioms eliminate_bad_count

end UCFH.ConditionalChoice
