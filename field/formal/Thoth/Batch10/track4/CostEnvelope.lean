import Mathlib.Data.Fintype.Basic
namespace CSC10.CostEnvelope
abbrev V (I : Type) := I → Nat
def below {I : Type} (a b : V I) := ∀ i, a i ≤ b i
def combine {I : Type} (root a b : V I) : V I := fun i => root i + max (a i) (b i)
theorem cap_iff {I : Type} (r a b cap : V I) :
    below (combine r a b) cap ↔ (∀ i, r i + a i ≤ cap i) ∧ (∀ i, r i + b i ≤ cap i) := by
  constructor
  · intro h
    exact ⟨fun i => le_trans (Nat.add_le_add_left (le_max_left _ _) _) (h i),
      fun i => le_trans (Nat.add_le_add_left (le_max_right _ _) _) (h i)⟩
  · rintro ⟨ha,hb⟩ i
    by_cases h : a i ≤ b i
    · simpa [combine,max_eq_right h] using hb i
    · simpa [combine,max_eq_left (le_of_not_ge h)] using ha i
theorem substitute_cheaper {I : Type} (r a b a' b' : V I) (h : below a' a)
    (k : below b' b) : below (combine r a' b') (combine r a b) := by
  exact fun i => Nat.add_le_add_left (max_le_max (h i) (k i)) _
def leftWorld : V Bool := fun i => if i then 9 else 2
def rightWorld : V Bool := fun i => if i then 2 else 9
theorem different_worst_worlds :
    (combine (fun _ => 0) leftWorld rightWorld true +
     combine (fun _ => 0) leftWorld rightWorld false = 18) ∧
    max (leftWorld true + leftWorld false) (rightWorld true + rightWorld false) = 11 := by decide
theorem no_joint_minima :
    ¬ ∃ v : Nat × Nat, (v = (1,4) ∨ v = (4,1)) ∧ v.1 ≤ 1 ∧ v.2 ≤ 1 := by
  rintro ⟨v,(rfl|rfl),a,b⟩ <;> contradiction
end CSC10.CostEnvelope
