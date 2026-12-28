import MathlibAffineFactors
import Mathlib.LinearAlgebra.Quotient

namespace UCFH.DegreeQuotient

set_option maxHeartbeats 1000000

open UCFH.AffineFactors
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def shift (v : V) (f : V → K) : V → K :=
  fun x => f (x + v)

def symbol (d : ℕ) :
    (V → K) →ₗ[K] ((V → K) ⧸ degreeSpace (K := K) (V := V) d) :=
  (degreeSpace (K := K) (V := V) d).mkQ

theorem symbol_eq_zero (d : ℕ) (f : V → K) :
    symbol (K := K) (V := V) d f = 0 ↔ f ∈ degreeSpace d := by
  change (degreeSpace (K := K) (V := V) d).mkQ f = 0 ↔ f ∈ degreeSpace d
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

theorem shift_sub_mem (d : ℕ) (v : V) (f : V → K)
    (hf : f ∈ degreeSpace (d + 1)) : shift v f - f ∈ degreeSpace d := by
  change derivative v f ∈ degreeSpace d
  exact derivative_mem d v f hf

theorem symbol_shift (d : ℕ) (v : V) (f : V → K)
    (hf : f ∈ degreeSpace (d + 1)) :
    symbol (K := K) (V := V) d (shift v f) = symbol (K := K) (V := V) d f := by
  have h := (symbol_eq_zero (K := K) (V := V) d (shift v f - f)).mpr (shift_sub_mem d v f hf)
  rw [map_sub] at h
  exact sub_eq_zero.mp h

theorem derivative_cocycle (f : V → K) (v w : V) :
    derivative (v + w) f = derivative v f + shift v (derivative w f) := by
  funext x
  change f (x + (v + w)) - f x =
    (f (x + v) - f x) + (f ((x + v) + w) - f (x + v))
  rw [← add_assoc x v w,
    add_comm (f (x + v) - f x) (f ((x + v) + w) - f (x + v)),
    sub_add_sub_cancel]

theorem derivative_symbol_add (d : ℕ) (f : V → K) (v w : V)
    (_hv : derivative v f ∈ degreeSpace (d + 1))
    (hw : derivative w f ∈ degreeSpace (d + 1)) :
    symbol (K := K) (V := V) d (derivative (v + w) f) =
      symbol (K := K) (V := V) d (derivative v f) + symbol (K := K) (V := V) d (derivative w f) := by
  rw [derivative_cocycle f v w, map_add, symbol_shift (K := K) (V := V) d v (derivative w f) hw]

theorem derivative_symbol_zero_iff (d : ℕ) (f : V → K) (v : V) :
    symbol (K := K) (V := V) d (derivative v f) = 0 ↔ derivative v f ∈ degreeSpace d :=
  symbol_eq_zero (K := K) (V := V) d (derivative v f)

#print axioms symbol_eq_zero
#print axioms shift_sub_mem
#print axioms symbol_shift
#print axioms derivative_cocycle
#print axioms derivative_symbol_add
#print axioms derivative_symbol_zero_iff

end UCFH.DegreeQuotient
