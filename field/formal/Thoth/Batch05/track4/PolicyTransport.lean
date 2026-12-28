import Lean

namespace CSC05.Transport

/-- A valid binary reply, not an absent, denied, or invalid receipt. -/
def flip (e b : Bool) : Bool := if e then !b else b

theorem flip_twice (e b : Bool) : flip e (flip e b) = b := by
  cases e <;> cases b <;> rfl

inductive Tree (Q G : Type) where
  | leaf (g : G)
  | ask (q : Q) (no yes : Tree Q G)

def observe (reply : H → Q → Bool) (h : H) : List (Q × Bool) → Prop
  | [] => True
  | (q,b) :: rest => reply h q = b ∧ observe reply h rest

def moveHistory (τ : Q → R) (ε : Q → Bool) (hist : List (Q × Bool)) :=
  hist.map fun p => (τ p.1, flip (ε p.1) p.2)

theorem survivor_iff (src : H → Q → Bool) (dst : K → R → Bool)
    (σ : H → K) (τ : Q → R) (ε : Q → Bool)
    (cells : ∀ h q, dst (σ h) (τ q) = flip (ε q) (src h q))
    (h : H) (hist : List (Q × Bool)) :
    observe dst (σ h) (moveHistory τ ε hist) ↔ observe src h hist := by
  induction hist with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨q,b⟩
    change (dst (σ h) (τ q) = flip (ε q) b ∧ _) ↔ (_ ∧ _)
    rw [cells]
    constructor
    · rintro ⟨ea, ha⟩
      exact ⟨by simpa only [flip_twice] using congrArg (flip (ε q)) ea, ih.mp ha⟩
    · rintro ⟨ea, ha⟩
      exact ⟨congrArg (flip (ε q)) ea, ih.mpr ha⟩

def trans (τ : Q → R) (ε : Q → Bool) (γ : G → V) : Tree Q G → Tree R V
  | .leaf g => .leaf (γ g)
  | .ask q l r =>
    if ε q then .ask (τ q) (trans τ ε γ r) (trans τ ε γ l)
    else .ask (τ q) (trans τ ε γ l) (trans τ ε γ r)

def run (reply : H → Q → Bool) (charge : Q → Bool → Nat) (h : H) :
    Tree Q G → G × Nat
  | .leaf g => (g,0)
  | .ask q l r =>
    let b := reply h q
    let out := if b then run reply charge h r else run reply charge h l
    (out.1, charge q b + out.2)

theorem cost_and_output (src : H → Q → Bool) (dst : K → R → Bool)
    (σ : H → K) (τ : Q → R) (ε : Q → Bool) (γ : G → V)
    (sc : Q → Bool → Nat) (tc : R → Bool → Nat)
    (cells : ∀ h q, dst (σ h) (τ q) = flip (ε q) (src h q))
    (costs : ∀ q b, tc (τ q) (flip (ε q) b) = sc q b)
    (h : H) (t : Tree Q G) :
    run dst tc (σ h) (trans τ ε γ t) = (γ (run src sc h t).1,(run src sc h t).2) := by
  induction t with
  | leaf g => rfl
  | ask q l r il ir =>
    have Hcost := costs q (src h q)
    cases e : ε q <;> cases b : src h q <;>
      simp [trans, run, e, b, cells, flip, il, ir] at Hcost ⊢ <;> rw [Hcost]

end CSC05.Transport
