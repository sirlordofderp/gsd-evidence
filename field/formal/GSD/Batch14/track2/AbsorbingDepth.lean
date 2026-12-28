import Lean

namespace GSD14.AbsorbingDepth
/-- The latent state is its distance to the absorbing state. -/
def endpoint (r t : Nat) := r-t

theorem comparison_is_threshold {a b r : Nat} (h : a < b) :
    endpoint r a = endpoint r b ↔ r ≤ a := by unfold endpoint; omega

theorem adjacent_separation {r a b : Nat} (h : a < b) :
    ((endpoint r a = endpoint r b) ∧ endpoint (r+1) a ≠ endpoint (r+1) b) ↔ a = r := by
  unfold endpoint; omega

theorem necessary_panel {n : Nat} (Q : Nat → Nat → Prop)
    (separates : ∀ r, r+1 < n → ∃ a b, Q a b ∧ a < b ∧
       endpoint r a = endpoint r b ∧ endpoint (r+1) a ≠ endpoint (r+1) b)
    (r : Nat) (hr : r+1 < n) : ∃ b, Q r b ∧ r+1 ≤ b := by
  obtain ⟨a,b,hab,lt,split⟩ := separates r hr
  obtain rfl := (adjacent_separation lt).1 split
  exact ⟨b,hab,lt⟩

theorem minimum_reset_price (a : Nat) :
    (∀ b, a < b → 2*a+1 ≤ a+b) ∧ a+(a+1)=2*a+1 := by
  constructor
  · intro b hb; omega
  · omega
end GSD14.AbsorbingDepth
