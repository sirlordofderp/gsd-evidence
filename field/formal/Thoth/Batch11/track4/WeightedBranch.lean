import Lean
namespace CSC11.WeightedBranch
variable {S : Type}
def total (p : S → Nat) : List S → Nat
  | [] => 0
  | x::xs => p x + total p xs
theorem branch_identity (w left right : S → Nat) (test : S → Bool) (c : Nat) (states : List S) :
    total (fun s => w s * (c + (if test s then left s else right s))) states =
    total w states * c +
    total (fun s => if test s then w s * left s else 0) states +
    total (fun s => if test s then 0 else w s * right s) states := by
  induction states with
  | nil => simp [total]
  | cons s xs ih =>
    simp only [total, ih, Nat.add_mul]
    cases test s <;> simp [Nat.mul_add] <;> omega
theorem residual_feasible (test : S → Bool) (left right : S → Nat) (states : List S)
    (c b : Nat) (hc : c ≤ b) :
    (∀ s ∈ states, c + (if test s then left s else right s) ≤ b) ↔
    (∀ s ∈ states, test s = true → left s ≤ b-c) ∧
    (∀ s ∈ states, test s = false → right s ≤ b-c) := by
  constructor
  · intro h
    constructor <;> intro s hs hh <;> specialize h s hs <;> simp [hh] at h <;> omega
  · rintro ⟨hl, hr⟩ s hs
    cases h : test s with
    | true => have := hl s hs h; simp; omega
    | false => have := hr s hs h; simp; omega
end CSC11.WeightedBranch
