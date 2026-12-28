import Lean

namespace GSD15.InvariantPad

/-- Project the two allowed pair exchanges in the (2,3,5) path fixture
onto the first site: an integer multiple of 3, including zero. -/
inductive Walk : Int → Int → Prop
  | refl (a) : Walk a a
  | push {a b : Int} (h : Walk a b) (k : Int) : Walk a (b + 3*k)

theorem preserves_residue {a b : Int} (h : Walk a b) : a % 3 = b % 3 := by
  induction h with
  | refl => rfl
  | push _ k ih => omega

theorem equal_charge_endpoints : 2*1 + 3*1 + 5*0 = 2*0 + 3*0 + 5*1 := by decide

theorem common_pad_still_fails (p : Int) : ¬ Walk (1+p) p := by
  intro h
  have z := preserves_residue h
  omega

end GSD15.InvariantPad
