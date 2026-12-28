import Mathlib.Tactic
namespace GSD7.Frontier
def possible : Nat → Nat → Nat → Prop
| 0, a, b => a = 0 ∧ b = 0
| n+1, a, b => (∃ c, possible n c b ∧ a = c + 2^n) ∨ (∃ c, possible n a c ∧ b = c + 2^n)

theorem exact_layer (n a b : Nat) : possible n a b ↔ a+b+1 = 2^n := by
  induction n generalizing a b with
  | zero => simp [possible]
  | succ n ih =>
    simp only [possible, ih, pow_succ]
    constructor
    · rintro (⟨c,h,e⟩|⟨c,h,e⟩) <;> omega
    · intro h
      by_cases g : 2^n ≤ a
      · exact Or.inl ⟨a-2^n,by omega,by omega⟩
      · exact Or.inr ⟨b-2^n,by omega,by omega⟩

theorem nondominance (n a b c d : Nat) (x : possible n a b) (y : possible n c d)
    (h : a ≤ c) (k : b ≤ d) : a=c ∧ b=d := by
  rw [exact_layer] at x y; omega

def configs (n : Nat) := {x : Nat × Nat // possible n x.1 x.2}
def param (n : Nat) : configs n ≃ Fin (2^n) where
  toFun x := ⟨x.val.1,by have h := (exact_layer n _ _).1 x.2; omega⟩
  invFun x := ⟨(x.val,2^n-1-x.val),(exact_layer n _ _).2 (by have h:=x.isLt; omega)⟩
  left_inv x := by apply Subtype.ext; apply Prod.ext; · rfl
                   · have h := (exact_layer n _ _).1 x.2
                     change 2^n-1-x.val.1 = x.val.2; omega
  right_inv x := by apply Fin.ext; rfl
theorem frontier_card (n : Nat) : Nat.card (configs n) = 2^n := by
  rw [Nat.card_congr (param n)]; simp
end GSD7.Frontier

#print axioms GSD7.Frontier.exact_layer
#print axioms GSD7.Frontier.nondominance
#print axioms GSD7.Frontier.frontier_card
