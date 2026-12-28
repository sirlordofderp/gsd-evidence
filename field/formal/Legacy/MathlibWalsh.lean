import MathlibCharacters
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace UCFH.Wave33

def boolSign (a : ZMod 2) : ℚ :=
  if a = 0 then 1 else -1

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have ht : a.val < 2 := ZMod.val_lt a
  have hv : a.val = 0 ∨ a.val = 1 := by omega
  rcases hv with h | h
  · left
    apply ZMod.val_injective 2
    simpa using h
  · right
    apply ZMod.val_injective 2
    simpa [ZMod.val_one_eq_one_mod] using h

theorem boolSign_add (a b : ZMod 2) :
    boolSign (a + b) = boolSign a * boolSign b := by
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  have htwo' : (2 : ZMod 2) = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl <;>
    norm_num [boolSign, htwo, htwo'] <;> exact htwo'

theorem boolSign_injective : Function.Injective boolSign := by
  intro a b
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl <;>
    norm_num [boolSign]

theorem boolSign_nonzero (a : ZMod 2) : boolSign a ≠ 0 := by
  rcases zmod_two_cases a with rfl | rfl <;> norm_num [boolSign]

universe u
variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]

def walsh (ell : V →ₗ[ZMod 2] ZMod 2) (x : V) : ℚ :=
  boolSign (ell x)

theorem walsh_add (ell : V →ₗ[ZMod 2] ZMod 2) (x y : V) :
    walsh ell (x + y) = walsh ell x * walsh ell y := by
  unfold walsh
  rw [map_add, boolSign_add]

theorem walsh_nonzero (ell : V →ₗ[ZMod 2] ZMod 2) (x : V) :
    walsh ell x ≠ 0 :=
  boolSign_nonzero (ell x)

theorem walsh_injective :
    Function.Injective (walsh (V := V)) := by
  intro ell m h
  apply LinearMap.ext
  intro x
  exact boolSign_injective (congrFun h x)

theorem distinct_walsh_has_witness (ell m : V →ₗ[ZMod 2] ZMod 2)
    (hne : ell ≠ m) : ∃ x, walsh ell x ≠ walsh m x := by
  classical
  by_contra h
  apply hne
  apply walsh_injective
  funext x
  by_contra hneq
  exact h ⟨x, hneq⟩

def walshChar (ell : V →ₗ[ZMod 2] ZMod 2) (g : Multiplicative V) : ℚ :=
  walsh ell (Multiplicative.toAdd g)

theorem walshChar_multiplicative (ell : V →ₗ[ZMod 2] ZMod 2) :
    UCFH.Wave31.Multiplicative (walshChar ell) := by
  intro g h
  change walsh ell (Multiplicative.toAdd g + Multiplicative.toAdd h) =
    walsh ell (Multiplicative.toAdd g) * walsh ell (Multiplicative.toAdd h)
  exact walsh_add ell _ _

theorem walshChar_cross_sum_zero [Fintype (Multiplicative V)]
    (ell m : V →ₗ[ZMod 2] ZMod 2) (hne : ell ≠ m) :
    (∑ g : Multiplicative V, walshChar ell g / walshChar m g) = 0 := by
  obtain ⟨x, hx⟩ := distinct_walsh_has_witness ell m hne
  exact UCFH.Wave31.cross_sum_zero (walshChar ell) (walshChar m)
    (walshChar_multiplicative ell) (walshChar_multiplicative m)
    (Multiplicative.ofAdd x) (walsh_nonzero m x) hx

#print axioms zmod_two_cases
#print axioms boolSign_add
#print axioms boolSign_injective
#print axioms boolSign_nonzero
#print axioms walsh_add
#print axioms walsh_nonzero
#print axioms walsh_injective
#print axioms distinct_walsh_has_witness
#print axioms walshChar_multiplicative
#print axioms walshChar_cross_sum_zero

end UCFH.Wave33
