import Lean
namespace CSC06.Capped

/-- A merged run exists only if both input words have such a run. -/
theorem merged_clamp (T x y d : Nat) (positive : 0 < T)
    (bit : d ≤ 1) (left : d ≤ x) (right : d ≤ y) :
    min T (min T x + min T y - d) = min T (x + y - d) := by
  omega

theorem sum_clamp (T x y : Nat) :
    min T (min T x + min T y) = min T (x+y) := by omega

def limit (cap : Nat) := (cap + 1)/2 + 1
def answer (cap len runs : Nat) : Nat :=
  if len ≥ limit cap then cap+1 else min (cap+1) (2*len-1+runs)

theorem root_cost (cap len runs : Nat) (nonempty : 0 < len) (bounded : runs ≤ len) :
    answer cap (min (limit cap) len) (min (limit cap) runs) =
    min (cap+1) (2*len-1+runs) := by
  simp only [answer, limit]; split <;> omega

theorem premature_clamp_wrong :
    min 1 (min 1 1 + min 1 1 - 1) = 1 ∧
    min 1 (min 1 1 + min 1 1) - 1 = 0 := by decide

theorem orientation_pruning_wrong :
    answer 1 1 1 = 2 ∧ answer 1 1 0 = 1 := by decide

end CSC06.Capped
