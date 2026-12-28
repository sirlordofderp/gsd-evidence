import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Defs
namespace CSC15.AnchoredTables

-- The extra row and column (none) fix both projections independently of the interior.
def extend {A B : Type} (f : A × B → Bool) : Option A → Option B → Bool
  | some a, some b => f (a,b)
  | _, _ => true

theorem full_projections {A B : Type} (f : A × B → Bool) :
    (∀ x, ∃ y, extend f x y = true) ∧ (∀ y, ∃ x, extend f x y = true) := by
  constructor
  · intro x; exact ⟨none, by cases x <;> rfl⟩
  · intro y; exact ⟨none, by cases y <;> rfl⟩

theorem interior_preserved {A B : Type} : Function.Injective (@extend A B) := by
  intro f g h; funext p; rcases p with ⟨a,b⟩
  exact congrArg (fun e => e (some a) (some b)) h

-- Only coding exact tables from this family is required to be lossless.
theorem fixed_width_floor (m n k : ℕ)
    (code : (Option (Fin m) → Option (Fin n) → Bool) → (Fin k → Bool))
    (lossless : ∀ f g : Fin m × Fin n → Bool,
      code (extend f) = code (extend g) → extend f = extend g) : m*n ≤ k := by
  have hi : Function.Injective (fun f : Fin m × Fin n → Bool => code (extend f)) :=
    fun {f g} eq => interior_preserved (lossless f g eq)
  have c := Fintype.card_le_of_injective _ hi
  have h : (2:ℕ)^(m*n) ≤ 2^k := by simpa [Fintype.card_fun] using c
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
end CSC15.AnchoredTables
