import MathlibSpherePacking
import MathlibBinomialTail
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace UCFH.SpherePacking
open UCFH.RobustCounting

abbrev MaskSize (k j : ℕ) := {s : Finset (Fin k) // s.card = j}

def maskSizePartition (k e : ℕ) :
    Mask k e ≃ (Σ j : Fin (e+1), MaskSize k j.val) where
  toFun s := ⟨⟨s.val.card, Nat.lt_succ_of_le s.property⟩, ⟨s.val, rfl⟩⟩
  invFun p := ⟨p.2.val, p.2.property.trans_le (Nat.le_of_lt_succ p.1.isLt)⟩
  left_inv s := by cases s; rfl
  right_inv p := by
    rcases p with ⟨⟨j,hj⟩,⟨s,hs⟩⟩
    change s.card = j at hs
    subst j
    rfl

theorem mask_size_card (k j : ℕ) : Fintype.card (MaskSize k j) = Nat.choose k j := by
  classical
  let s := (Finset.univ : Finset (Fin k)).powersetCard j
  have hs (t : Finset (Fin k)) : t.card = j ↔ t ∈ s := by
    simp [s, Finset.mem_powersetCard]
  let equiv : MaskSize k j ≃ {t : Finset (Fin k) // t ∈ s} :=
    { toFun := fun t => ⟨t.val, (hs t.val).mp t.property⟩
      invFun := fun t => ⟨t.val, (hs t.val).mpr t.property⟩
      left_inv := by intro t; rfl
      right_inv := by intro t; rfl }
  calc
    Fintype.card (MaskSize k j) = Fintype.card {t : Finset (Fin k) // t ∈ s} :=
      Fintype.card_congr equiv
    _ = s.card := Fintype.card_of_subtype s (fun _ => Iff.rfl)
    _ = Nat.choose k j := by simp [s, Finset.card_powersetCard]

theorem mask_volume (k e : ℕ) : Fintype.card (Mask k e) = binomialTail k (e+1) := by
  classical
  rw [Fintype.card_congr (maskSizePartition k e), Fintype.card_sigma]
  simp only [mask_size_card, binomialTail]
  rw [Fin.sum_univ_eq_sum_range]

theorem sphere_packing {I : Type*} [Fintype I] {k e : ℕ} (code : I → Word k)
    (decode : Word k → Option I)
    (ok : ∀ (i : I) (s : Mask k e), decode (flip (code i) s.1) = some i) :
    Fintype.card I * binomialTail k (e+1) ≤ 2^k := by
  rw [← mask_volume]
  exact decoder_packing_bound code decode ok

#print axioms maskSizePartition
#print axioms mask_size_card
#print axioms mask_volume
#print axioms sphere_packing

end UCFH.SpherePacking
