import Lean

/-! Exact Boolean ANF comparison under an independently supplied degree bound.
Source: continuous_omega50/C46/G4/report.md, lines 4 and 6. -/
namespace GSD.B26.BooleanDegreePatch

/-- Vectors encode both input assignments and the squarefree monomial supports. -/
def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def weight : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n+1, (false, x) => weight n x
  | n+1, (true, x) => (weight n x).succ

/-- Evaluate a coefficient table via p(x₁,u) = p₀(u) XOR x₁ p₁(u). -/
def eval : (n : Nat) → (Cube n → Bool) → Cube n → Bool
  | 0, p, _ => p ()
  | n+1, p, (false,u) => eval n (fun t => p (false,t)) u
  | n+1, p, (true,u) =>
    xor (eval n (fun t => p (false,t)) u) (eval n (fun t => p (true,t)) u)

def DegreeLE (n k : Nat) (p : Cube n → Bool) : Prop :=
  ∀ t, k < weight n t → p t = false

/-- Exact values at supports of weight at most k identify the entire promised coefficient table. -/
theorem low_weight_identifies_coefficients (n k : Nat) (p q : Cube n → Bool)
    (hp : DegreeLE n k p) (hq : DegreeLE n k q)
    (h : ∀ x, weight n x ≤ k → eval n p x = eval n q x) : p = q := by
  induction n generalizing k with
  | zero =>
    funext t
    cases t
    exact h () (Nat.zero_le _)
  | succ n ih =>
    have hp0 : DegreeLE n k (fun t => p (false,t)) := fun t ht => hp (false,t) ht
    have hq0 : DegreeLE n k (fun t => q (false,t)) := fun t ht => hq (false,t) ht
    have h0 : ∀ x, weight n x ≤ k →
        eval n (fun t => p (false,t)) x = eval n (fun t => q (false,t)) x :=
      fun x hx => h (false,x) hx
    have eq0 := ih k _ _ hp0 hq0 h0
    funext t
    obtain ⟨b,u⟩ := t
    cases b with
    | false => exact congrFun eq0 u
    | true =>
      cases k with
      | zero =>
        exact (hp (true,u) (Nat.zero_lt_succ _)).trans
          (hq (true,u) (Nat.zero_lt_succ _)).symm
      | succ m =>
        have hp1 : DegreeLE n m (fun t => p (true,t)) :=
          fun t ht => hp (true,t) (Nat.succ_lt_succ ht)
        have hq1 : DegreeLE n m (fun t => q (true,t)) :=
          fun t ht => hq (true,t) (Nat.succ_lt_succ ht)
        have h1 : ∀ x, weight n x ≤ m →
            eval n (fun t => p (true,t)) x = eval n (fun t => q (true,t)) x := by
          intro x hx
          have he := h (true,x) (Nat.succ_le_succ hx)
          change xor _ _ = xor _ _ at he
          change xor (eval n (fun t => p (false,t)) x) _ = _ at he
          rw [eq0] at he
          exact (Bool.xor_left_inj _ _ _).mp he
        exact congrFun (ih m _ _ hp1 hq1 h1) u

/-- With the same degree cap on both tables, low-support equality is equivalent to
agreement everywhere. The promise on the protected source is a separate hypothesis. -/
theorem low_weight_iff_full (n k : Nat) (p q : Cube n → Bool)
    (hp : DegreeLE n k p) (hq : DegreeLE n k q) :
    (∀ x, weight n x ≤ k → eval n p x = eval n q x) ↔
    (∀ x, eval n p x = eval n q x) := by
  constructor
  · intro h
    rw [low_weight_identifies_coefficients n k p q hp hq h]
    exact fun _ => rfl
  · exact fun h x _ => h x

/-- The cubic monomial in the archived missed-degree example, restricted to its three active bits. -/
def cubic (x : Cube 3) : Bool := x.1 && x.2.1 && x.2.2.1

theorem cubic_misses_all_low_supports :
    (∀ x : Cube 3, weight 3 x ≤ 2 →
      eval 3 cubic x = eval 3 (fun _ => false) x) ∧
    eval 3 cubic (true,true,true,()) ≠ eval 3 (fun _ => false) (true,true,true,()) := by
  constructor
  · rintro ⟨a,b,c,u⟩
    cases u <;> cases a <;> cases b <;> cases c <;> decide
  · decide

end GSD.B26.BooleanDegreePatch
