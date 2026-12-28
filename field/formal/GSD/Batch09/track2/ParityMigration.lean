namespace GSD09.ParityMigration

def P (s : Bool × Bool) := xor s.1 s.2

inductive Read where | none | left | right
deriving DecidableEq

def read : Read → Bool × Bool → Bool
  | .none, _ => false
  | .left, s => s.1
  | .right, s => s.2

def works (r : Read) := ∃ D : Bool → Bool → Bool × Bool, ∀ s, D (P s) (read r s) = s

theorem suffices_left : works .left := by
  refine ⟨fun p b => (b,xor p b),?_⟩
  rintro ⟨x,y⟩; cases x <;> cases y <;> rfl

theorem suffices_right : works .right := by
  refine ⟨fun p b => (xor p b,b),?_⟩
  rintro ⟨x,y⟩; cases x <;> cases y <;> rfl

theorem no_replay_fails : ¬ works .none := by
  rintro ⟨D,h⟩
  have ha := h (false,false)
  have hb := h (true,true)
  change D false false = (false,false) at ha
  change D false false = (true,true) at hb
  rw [ha] at hb; cases hb

def price (a b : Nat) : Read → Nat | .none => 0 | .left => a | .right => b

theorem exact_price (a b cap : Nat) :
    (∃ r : Read, works r ∧ price a b r ≤ cap) ↔ min a b ≤ cap := by
  constructor
  · rintro ⟨r,hr,hc⟩
    cases r with
    | none => exact (no_replay_fails hr).elim
    | left => exact Nat.le_trans (Nat.min_le_left _ _) hc
    | right => exact Nat.le_trans (Nat.min_le_right _ _) hc
  · intro h
    by_cases hab : a ≤ b
    · exact ⟨.left,suffices_left,by simpa [price,Nat.min_eq_left hab] using h⟩
    · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hab)
      exact ⟨.right,suffices_right,by simpa [price,Nat.min_eq_right hba] using h⟩

end GSD09.ParityMigration
