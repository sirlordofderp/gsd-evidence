import Lean
/- C035: sealed, shared two-input Boolean law and left fold. Atom bit values 0,1
   at the same pixel must already be calibrated. A certificate for this pixel
   is not a certificate for a different grounding or a different source law. -/
namespace CSC04.ContextProbes
abbrev Law := Bool → Bool → Bool
def triple (f : Law) (i j : Bool) : Bool := f (f i j) j
theorem or_probe (f : Law) (j : Bool) :
    triple f true j = (f false j || f true j) := by
  unfold triple
  cases hy : f true j <;> simp [hy]
theorem and_probe (f : Law) (j : Bool) :
    triple f false j = (f false j && f true j) := by
  unfold triple
  cases hx : f false j <;> simp [hx]
theorem zero_certificate (f : Law) :
    (∀ j, triple f true j = false) ↔ ∀ i j, f i j = false := by
  constructor
  · intro h i j
    have hj := h j; rw [or_probe] at hj
    cases i <;> cases ha : f false j <;> cases hb : f true j <;> simp_all
  · intro h j; exact h _ _
theorem one_certificate (f : Law) :
    (∀ j, triple f false j = true) ↔ ∀ i j, f i j = true := by
  constructor
  · intro h i j
    have hj := h j; rw [and_probe] at hj
    cases i <;> cases ha : f false j <;> cases hb : f true j <;> simp_all
  · intro h j; exact h _ _
def nand (a b : Bool) := !(a && b)
theorem fold_convention_changes_output :
    nand (nand false false) true = false ∧ nand false (nand false true) = true :=
  ⟨rfl,rfl⟩
end CSC04.ContextProbes
