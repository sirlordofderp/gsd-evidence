import MathlibPairCover
import Mathlib.Data.List.Basic

namespace UCFH.ProbeBounds

open UCFH.PairCover
variable {V I : Type*} [AddCommGroup V] [Module Bit V] [Fintype I]

def fixedSignature (forms : I → V →ₗ[Bit] Bit) (probes : List V)
    (i : I) : Fin probes.length → Bit :=
  fun j => forms i (probes.get j)

theorem fixed_signature_injective (forms : I → V →ₗ[Bit] Bit) (probes : List V)
    (h : Function.Injective (signature forms probes)) :
    Function.Injective (fixedSignature forms probes) := by
  intro i j he
  apply h
  apply List.ext_get_iff.mpr
  constructor
  · simp [signature]
  · intro n hi _
    have hn : n < probes.length := by simpa [signature] using hi
    have hj := congrFun he ⟨n, hn⟩
    simpa [signature, fixedSignature] using hj

theorem common_probe_lower_bound (forms : I → V →ₗ[Bit] Bit) (probes : List V)
    (h : Function.Injective (signature forms probes)) :
    Fintype.card I ≤ 2 ^ probes.length := by
  have hc := Fintype.card_le_of_injective (fixedSignature forms probes)
    (fixed_signature_injective forms probes h)
  simpa [Bit] using hc

theorem common_probe_upper_from_bit_budget [Fintype V] [DecidableEq I]
    (forms : I → V →ₗ[Bit] Bit) (hf : Function.Injective forms) (L : ℕ)
    (hL : Fintype.card I ≤ 2^L) :
    ∃ probes : List V, probes.length ≤ L+L+1 ∧
      Function.Injective (signature forms probes) := by
  apply separate_pairs_square_bound forms hf
  calc
    Fintype.card I * Fintype.card I ≤ (2:ℕ)^L * 2^L := Nat.mul_le_mul hL hL
    _ = 2^(L+L) := (pow_add (2:ℕ) L L).symm
    _ < 2^(L+L+1) := by
      rw [pow_succ, mul_two]
      exact Nat.lt_add_of_pos_right (pow_pos (by decide : 0 < (2:ℕ)) _)

theorem compared_with_any_probe_list [Fintype V] [DecidableEq I]
    (forms : I → V →ₗ[Bit] Bit) (hf : Function.Injective forms)
    (old : List V) (hinj : Function.Injective (signature forms old)) :
    ∃ probes : List V, probes.length ≤ old.length+old.length+1 ∧
      Function.Injective (signature forms probes) :=
  common_probe_upper_from_bit_budget forms hf old.length
    (common_probe_lower_bound forms old hinj)

#print axioms fixed_signature_injective
#print axioms common_probe_lower_bound
#print axioms common_probe_upper_from_bit_budget
#print axioms compared_with_any_probe_list

end UCFH.ProbeBounds
