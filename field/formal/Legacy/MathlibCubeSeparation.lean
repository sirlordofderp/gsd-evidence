import MathlibBooleanCube
import MathlibBooleanUpper

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.BooleanCubeSeparation

open Wave36

abbrev Cube (n : ℕ) := Bits n
abbrev WalshState (n : ℕ) := NonzeroParity n → ℚ

def rawTranslate (n : ℕ) (h x : Cube n) : Cube n := h + x

def rawProbe (n : ℕ) (x : Cube n) (a : NonzeroParity n) : ZMod 2 :=
  dot n a.1 x

def signedProbe (n : ℕ) (x : Cube n) (a : NonzeroParity n) : ℚ :=
  UCFH.Wave33.boolSign (rawProbe n x a)

theorem raw_state_count (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  change Fintype.card (Fin n → ZMod 2) = 2 ^ n
  rw [Fintype.card_pi]
  simp [ZMod.card]

theorem raw_interface (n : ℕ) (h k x : Cube n) (a : NonzeroParity n) :
    rawTranslate n h (rawTranslate n k x) = rawTranslate n (h + k) x ∧
    signedProbe n (rawTranslate n h x) a =
      signedProbe n h a * signedProbe n x a := by
  exact ⟨(add_assoc h k x).symm, UCFH.Wave33.walsh_add (dot n a.1) h x⟩

theorem exact_readout_state_count (n : ℕ) {S : Type*} [Fintype S]
    (encode : Cube n → S) (query : S → NonzeroParity n → ZMod 2)
    (exactProbe : ∀ x a, query (encode x) a = rawProbe n x a) :
    2 ^ n ≤ Fintype.card S := by
  have hinj : Function.Injective encode := by
    intro x y he
    funext j
    let a : NonzeroParity n := ⟨unit n j, by
      intro hu
      have huj : unit n j j = 0 := congrFun hu j
      have hbad : (1 : ZMod 2) = 0 := by
        simpa [unit] using huj
      exact (by decide : (1 : ZMod 2) ≠ 0) hbad⟩
    have hh : rawProbe n x a = rawProbe n y a := by
      calc
        rawProbe n x a = query (encode x) a := (exactProbe x a).symm
        _ = query (encode y) a := congrArg (fun s => query s a) he
        _ = rawProbe n y a := exactProbe y a
    have flip (v : Cube n) : rawProbe n v a = v j := by
      change dot n (unit n j) v = v j
      have swap : dot n (unit n j) v = dot n v (unit n j) := by
        change (∑ i : Fin n, unit n j i * v i) = ∑ i : Fin n, v i * unit n j i
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      exact swap.trans (dot_unit n v j)
    exact (flip x).symm.trans (hh.trans (flip y))
  rw [← raw_state_count n]
  exact Fintype.card_le_of_injective encode hinj

theorem cube_floor_attained (n : ℕ) :
    ∃ (z : Cube n → WalshState n)
      (T : Cube n → WalshState n →ₗ[ℚ] WalshState n)
      (read : NonzeroParity n → WalshState n →ₗ[ℚ] ℚ),
      (∀ h x, z (h + x) = T h (z x) + 0) ∧
      (∀ a x, 0 < signedProbe n x a * (read a (z x) + 0)) ∧
      finrank ℚ (WalshState n) = 2 ^ n - 1 := by
  letI : Fintype (Multiplicative (Cube n)) := inferInstanceAs (Fintype (Cube n))
  obtain ⟨z, T, read, hupdate, hprobe, hdim⟩ :=
    UCFH.BooleanUpper.exact_coordinate_floor_attained
      (fun a : NonzeroParity n => dot n a.1)
  refine ⟨z, T, read, ?_, hprobe, hdim.trans (nonzeroParity_card n)⟩
  intro h x
  simpa only [boolean_neg_identity n h] using hupdate h x

#print axioms all_nonzero_parity_dimension
#print axioms raw_state_count
#print axioms raw_interface
#print axioms exact_readout_state_count
#print axioms cube_floor_attained

end UCFH.BooleanCubeSeparation
