import Mathlib.Tactic

namespace GSD19.LateDisplacement

-- The same pre-context code has to work for the two roles y and y+d for *each* d≠0.
theorem late_code_injective {A C : Type*} [AddCommGroup A] (code : A → C)
    (read : C → A → A → A)
    (ok : ∀ y d : A, d ≠ 0 → read (code y) d y = y ∧ read (code (y+d)) d y = y+d) :
    Function.Injective code := by
  intro r t eqc
  by_contra ne
  have d : t-r ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have e : r + (t-r) = t := by abel
  obtain ⟨h₁,h₂⟩ := ok r (t-r) d
  rw [e] at h₂
  exact ne (h₁.symm.trans (by rwa [eqc]))

theorem paid_bit_no_cache {A : Type*} [AddCommGroup A] (y d : A) (b : Bool) :
    y + (if b then d else 0) = (if b then y+d else y) := by cases b <;> simp

theorem constant_cache_cannot_resolve {A : Type*} [AddCommGroup A] (y d : A)
    (hne : d ≠ 0) (guess : A) : ¬(guess = y ∧ guess = y+d) := by
  rintro ⟨h₁,h₂⟩
  have he := h₁.symm.trans h₂
  exact hne (by simpa using he.symm)

-- Concrete early-context witness at p=5. Multiplication by d^3 normalizes the step.
def early5 (d r : Fin 5) : Fin 3 :=
  if r=0 then 2 else if (r*d^3).val % 2 = 0 then 0 else 1

theorem early5_separates : ∀ d : Fin 5, d ≠ 0 → ∀ y : Fin 5,
    early5 d y ≠ early5 d (y+d) := by decide

theorem early5_decodes (d y r : Fin 5) (hd : d ≠ 0) (hr : r=y ∨ r=y+d) :
    (if early5 d r = early5 d y then y else y+d) = r := by
  rcases hr with hy | hy
  · simp [hy]
  · simp [hy, Ne.symm (early5_separates d hd y)]

theorem early5_two_colors_impossible (c : Fin 5 → Bool) :
    ¬ (∀ y : Fin 5, c y ≠ c (y+1)) := by
  intro h
  have cyc : ∀ a b c d e : Bool, ¬(a≠b ∧ b≠c ∧ c≠d ∧ d≠e ∧ e≠a) := by decide
  exact cyc _ _ _ _ _ ⟨h 0,h 1,h 2,h 3,h 4⟩

end GSD19.LateDisplacement
