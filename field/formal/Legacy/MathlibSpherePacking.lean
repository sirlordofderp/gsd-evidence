import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

namespace UCFH.SpherePacking

abbrev Word (k : ℕ) := Fin k → Bool
abbrev Mask (k e : ℕ) := {s : Finset (Fin k) // s.card ≤ e}

def flip {k : ℕ} (w : Word k) (s : Finset (Fin k)) : Word k :=
  fun x => if x ∈ s then !w x else w x

theorem flip_eq_iff {k : ℕ} (w : Word k) (s t : Finset (Fin k)) :
    flip w s = flip w t ↔ s = t := by
  constructor
  · intro h
    ext x
    have hx := congrFun h x
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;>
      cases hw : w x <;> simp_all [flip]
  · rintro rfl
    rfl

theorem flip_pair_injective {I : Type*} {k e : ℕ} (code : I → Word k)
    (unique : ∀ (i j : I) (s t : Mask k e),
      flip (code i) s.1 = flip (code j) t.1 → i = j) :
    Function.Injective (fun p : I × Mask k e => flip (code p.1) p.2.1) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  change flip (code i) s.1 = flip (code j) t.1 at h
  have hij := unique i j s t h
  subst j
  have hst : s = t := Subtype.ext ((flip_eq_iff (code i) s.1 t.1).mp h)
  subst t
  rfl

theorem mask_packing_bound {I : Type*} [Fintype I] {k e : ℕ} (code : I → Word k)
    (unique : ∀ (i j : I) (s t : Mask k e),
      flip (code i) s.1 = flip (code j) t.1 → i = j) :
    Fintype.card I * Fintype.card (Mask k e) ≤ 2^k := by
  classical
  have h := Fintype.card_le_of_injective _ (flip_pair_injective code unique)
  simpa [Word, Fintype.card_fun] using h

theorem decoder_packing_bound {I : Type*} [Fintype I] {k e : ℕ} (code : I → Word k)
    (decode : Word k → Option I)
    (ok : ∀ (i : I) (s : Mask k e), decode (flip (code i) s.1) = some i) :
    Fintype.card I * Fintype.card (Mask k e) ≤ 2^k := by
  apply mask_packing_bound code
  intro i j s t h
  have hd := congrArg decode h
  rw [ok, ok] at hd
  exact Option.some.inj hd

#print axioms flip_eq_iff
#print axioms flip_pair_injective
#print axioms mask_packing_bound
#print axioms decoder_packing_bound

end UCFH.SpherePacking
