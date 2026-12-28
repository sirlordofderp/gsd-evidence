import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace CSC18.ReceiptPairs
variable {I : Type*} [DecidableEq I]
def diag : I ↪ I × I := ⟨fun i => (i,i), fun _ _ h => congrArg Prod.fst h⟩
def shared (L R : Finset I) := (L ∩ R).map diag
def eligible (L R : Finset I) := (L.product R) \ shared L R

theorem shared_subset (L R : Finset I) : shared L R ⊆ L.product R := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
  exact Finset.mem_product.mpr (Finset.mem_inter.mp hi)

theorem eligible_iff (L R : Finset I) (i j : I) :
    (i,j) ∈ eligible L R ↔ i ∈ L ∧ j ∈ R ∧ i ≠ j := by
  constructor
  · intro hm
    obtain ⟨h, d⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
    refine ⟨hi, hj, ?_⟩
    rintro rfl
    exact d (Finset.mem_map.mpr ⟨i, Finset.mem_inter.mpr ⟨hi,hj⟩,rfl⟩)
  · rintro ⟨hi,hj,ne⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩, ?_⟩
    rintro h
    obtain ⟨k,_,eq⟩ := Finset.mem_map.mp h
    exact ne ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq))

theorem exact_pair_count (L R : Finset I) :
    (eligible L R).card = L.card * R.card - (L ∩ R).card := by
  rw [eligible, Finset.card_sdiff (shared_subset L R), shared, Finset.card_map]
  exact congrArg (fun n => n - (L ∩ R).card) (Finset.card_product L R)

end CSC18.ReceiptPairs
