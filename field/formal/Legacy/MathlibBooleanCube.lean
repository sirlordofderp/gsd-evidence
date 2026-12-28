import MathlibBooleanBound
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave36

abbrev Bits (n : ℕ) := Fin n → ZMod 2

abbrev NonzeroParity (n : ℕ) := {a : Bits n // a ≠ 0}

def dot (n : ℕ) (a : Bits n) : Bits n →ₗ[ZMod 2] ZMod 2 where
  toFun := fun x => ∑ k : Fin n, a k * x k
  map_add' := by
    intro x y
    change (∑ k : Fin n, a k * (x k + y k)) =
      (∑ k : Fin n, a k * x k) + ∑ k : Fin n, a k * y k
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro s x
    change (∑ k : Fin n, a k * (s * x k)) = s * ∑ k : Fin n, a k * x k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ac_rfl

def unit (n : ℕ) (j : Fin n) : Bits n :=
  fun k => if k = j then 1 else 0

theorem dot_unit (n : ℕ) (a : Bits n) (j : Fin n) :
    dot n a (unit n j) = a j := by
  change (∑ k : Fin n, a k * unit n j k) = a j
  rw [Finset.sum_eq_single j]
  · simp [unit]
  · intro k _ hkj
    simp [unit, hkj]
  · intro h
    exact (h (Finset.mem_univ j)).elim

theorem dot_injective (n : ℕ) : Function.Injective (dot n) := by
  intro a b h
  funext j
  have hh := congrArg (fun f : Bits n →ₗ[ZMod 2] ZMod 2 => f (unit n j)) h
  simpa only [dot_unit] using hh

theorem dot_nonzero (n : ℕ) (a : NonzeroParity n) :
    dot n a.1 ≠ 0 := by
  intro h
  apply a.2
  funext j
  have hh := congrArg (fun f : Bits n →ₗ[ZMod 2] ZMod 2 => f (unit n j)) h
  simpa only [dot_unit, LinearMap.zero_apply, Pi.zero_apply] using hh

theorem nonzeroParity_card (n : ℕ) : Fintype.card (NonzeroParity n) = 2^n - 1 := by
  classical
  let e : {a : Bits n // a = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, rfl⟩
      left_inv := by
        intro a
        exact Subtype.ext a.property.symm
      right_inv := by intro a; cases a; rfl }
  have hzero : Fintype.card {a : Bits n // a = 0} = 1 := by
    simpa using Fintype.card_congr e
  have hall : Fintype.card (Bits n) = 2^n := by
    change Fintype.card (Fin n → ZMod 2) = 2^n
    rw [Fintype.card_pi]
    simp [ZMod.card]
  change Fintype.card {a : Bits n // ¬ a = 0} = 2^n - 1
  rw [Fintype.card_subtype_compl (fun a : Bits n => a = 0), hall, hzero]

theorem boolean_neg_identity (n : ℕ) (x : Bits n) : -x = x := by
  funext j
  change -(x j) = x j
  rcases UCFH.Wave33.zmod_two_cases (x j) with hz | ho
  · simp [hz]
  · rw [ho] <;> decide

universe u
variable {E : Type u} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

theorem all_nonzero_parity_dimension (n : ℕ)
    (encode : Bits n → E) (T : Bits n → E →ₗ[ℚ] E) (offset : Bits n → E)
    (reader : NonzeroParity n → E →ₗ[ℚ] ℚ) (bias : NonzeroParity n → ℚ)
    (equivariant : ∀ h x : Bits n, encode (h + x) = T h (encode x) + offset h)
    (strict : ∀ (a : NonzeroParity n) x,
      0 < UCFH.Wave33.walsh (dot n a.1) x * (reader a (encode x) + bias a)) :
    2^n - 1 ≤ finrank ℚ E := by
  letI : Fintype (Multiplicative (Bits n)) := inferInstanceAs (Fintype (Bits n))
  have hlo : Fintype.card (NonzeroParity n) ≤ finrank ℚ E :=
    UCFH.Wave35.boolean_affine_threshold_dimension (fun a : NonzeroParity n => dot n a.1)
      (fun _ _ h => Subtype.ext (dot_injective n h))
      (dot_nonzero n) encode T offset reader bias
      (fun h x => by rw [boolean_neg_identity n h]; exact equivariant h x) strict
  rwa [nonzeroParity_card n] at hlo

#print axioms dot_unit
#print axioms dot_injective
#print axioms nonzeroParity_card
#print axioms all_nonzero_parity_dimension

end UCFH.Wave36
