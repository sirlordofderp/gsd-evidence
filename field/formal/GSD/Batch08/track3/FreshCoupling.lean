import Mathlib.Tactic
namespace GSD8.FreshCoupling
/-- True selects an action whose observed marginal bit is complemented.
    The history is stored in reverse order. -/
def bit (flip u : Bool) := if flip then !u else u
theorem undo (f u : Bool) : bit f (bit f u) = u := by cases f <;> cases u <;> rfl
def encode (policy : List Bool → Bool) (hist : List Bool) : List Bool → List Bool
  | [] => []
  | u :: us => let v := bit (policy hist) u; v :: encode policy (v :: hist) us
def decode (policy : List Bool → Bool) (hist : List Bool) : List Bool → List Bool
  | [] => []
  | v :: vs => bit (policy hist) v :: decode policy (v :: hist) vs
theorem round_input (p : List Bool → Bool) (h x : List Bool) : decode p h (encode p h x) = x := by
  induction x generalizing h with
  | nil => rfl
  | cons u us ih => simp [encode,decode,undo,ih]
theorem round_output (p : List Bool → Bool) (h x : List Bool) : encode p h (decode p h x) = x := by
  induction x generalizing h with
  | nil => rfl
  | cons u us ih => simp [encode,decode,undo,ih]
theorem same_length (p : List Bool → Bool) (h x : List Bool) : (encode p h x).length = x.length := by
  induction x generalizing h with
  | nil => rfl
  | cons u us ih => simp [encode,ih]
theorem unique_preimage (p : List Bool → Bool) (h y : List Bool) :
    ∃! x, encode p h x = y ∧ x.length = y.length := by
  refine ⟨decode p h y, ⟨round_output p h y, ?_⟩, ?_⟩
  · rw [← same_length p h (decode p h y), round_output]
  · intro z hz
    rw [← hz.1, round_input]
theorem paired_agreement (theta u : Bool) : (bit theta u = u) ↔ theta = false := by
  cases theta <;> cases u <;> decide
theorem absolute_minimax (e : ℚ) :
    (∃ a : ℚ, |a-0| ≤ e ∧ |a-1| ≤ e) ↔ 1/2 ≤ e := by
  constructor
  · rintro ⟨a,h,k⟩
    have H := (abs_le.mp h).2
    have K := (abs_le.mp k).1
    linarith
  · intro h
    refine ⟨1/2, (abs_le.mpr ⟨?_, ?_⟩), (abs_le.mpr ⟨?_, ?_⟩)⟩ <;> linarith
end GSD8.FreshCoupling
