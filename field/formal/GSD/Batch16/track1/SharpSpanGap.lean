import Mathlib.LinearAlgebra.Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace GSD16.SharpSpan
abbrev Point := Bool × Bool
variable {K : Type*} [Field K]
def a : Point → K := fun p => if p.1 then 1 else 0
def b : Point → K := fun p => if p.2 then 1 else 0

def additiveFaces : Submodule K (Point → K) where
  carrier := {f | f (true,true) + f (false,false) = f (true,false) + f (false,true)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change f _ + f _ = f _ + f _ at hf
    change g _ + g _ = g _ + g _ at hg
    change (f _ + g _) + (f _ + g _) = (f _ + g _) + (f _ + g _)
    rw [add_add_add_comm, hf, hg, add_add_add_comm (f (true,false))]
  smul_mem' := by
    intro k f hf
    change f _ + f _ = f _ + f _ at hf
    change k * f _ + k * f _ = k * f _ + k * f _
    rw [← mul_add, ← mul_add, hf]

def bank : Set (Point → K) := {1, a, b}
def linearBank : Submodule K (Point → K) := Submodule.span K bank

theorem span_le_faces : linearBank (K := K) ≤ additiveFaces := by
  apply Submodule.span_le.mpr
  intro f hf
  rcases hf with (rfl | rfl | rfl)
  all_goals change _ + _ = _ + _
  all_goals simp [a,b]

theorem span_eq_faces : linearBank (K := K) = additiveFaces := by
  apply le_antisymm span_le_faces
  intro f hf
  change f (true,true) + f (false,false) = f (true,false) + f (false,true) at hf
  have h1 : (1 : Point → K) ∈ linearBank := Submodule.subset_span (by simp [bank])
  have ha : (a : Point → K) ∈ linearBank := Submodule.subset_span (by simp [bank])
  have hb : (b : Point → K) ∈ linearBank := Submodule.subset_span (by simp [bank])
  let c := f (false,false)
  have h : f = c • (1 : Point → K) + (f (true,false) - c) • a + (f (false,true) - c) • b := by
    ext ⟨i,j⟩
    cases i <;> cases j <;> simp [a,b,c,sub_eq_add_neg] <;> try ring
    linear_combination hf
  rw [h]
  exact (linearBank.add_mem (linearBank.add_mem (linearBank.smul_mem _ h1)
    (linearBank.smul_mem _ ha)) (linearBank.smul_mem _ hb))

theorem joint_not_in_span : (a * b : Point → K) ∉ linearBank := by
  intro h
  have he := span_le_faces h
  change (a * b : Point → K) _ + _ = _ + _ at he
  simpa [a,b] using he

theorem separates (p q : Point) (hpq : p ≠ q) :
    a (K := K) p ≠ a q ∨ b (K := K) p ≠ b q := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all [a,b]
end GSD16.SharpSpan
