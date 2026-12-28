import Mathlib.LinearAlgebra.FiniteDimensional
import Lean.Elab.Tactic.Omega

/- Ω100 C55/G3. W is the desired row space, S the supplied retained
   row space, and L the licensed late row space. A late subspace is
   implementable by its dimension many probes only when each of its
   basis rows is separately eligible as one query. -/
namespace GSD.B25.LicensedLateRows

open Module FiniteDimensional

variable {K V : Type*}
  [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem feasible_iff (S L W : Submodule K V) :
    (∃ P : Submodule K V, P ≤ L ∧ W ≤ S ⊔ P) ↔ W ≤ S ⊔ L := by
  constructor
  · rintro ⟨P, hP, hW⟩
    exact hW.trans (sup_le_sup_left hP S)
  · intro h
    exact ⟨L, le_rfl, h⟩

theorem exact_dimension (S L W : Submodule K V) (hW : W ≤ S ⊔ L) :
    ∃ P : Submodule K V, P ≤ L ∧ Disjoint S P ∧
      S ⊔ P = S ⊔ W ∧ finrank K P = finrank K W - finrank K (S ⊓ W : Submodule K V) := by
  let C := L ⊓ (S ⊔ W)
  have hSC : S ⊔ C = S ⊔ W := by
    dsimp only [C]
    rw [← sup_inf_assoc_of_le L (@le_sup_left _ _ S W),
      inf_eq_right.mpr (sup_le le_sup_left hW)]
  obtain ⟨Q, hQ⟩ := (S ⊓ C).exists_isCompl
  let P := C ⊓ Q
  have hPC : P ≤ C := inf_le_left
  have hP : Disjoint (S ⊓ C) P := hQ.disjoint.mono_right inf_le_right
  have hC : (S ⊓ C) ⊔ P = C := by
    dsimp only [P]
    rw [sup_comm, inf_sup_assoc_of_le Q (@inf_le_right _ _ S C),
      sup_comm Q, hQ.sup_eq_top, inf_top_eq]
  have hDis : Disjoint S P := by
    rw [disjoint_iff] at hP ⊢
    rwa [inf_assoc, inf_eq_right.mpr hPC] at hP
  have hSP : S ⊔ P = S ⊔ W := by
    calc
      S ⊔ P = S ⊔ ((S ⊓ C) ⊔ P) := by
        rw [← sup_assoc, show S ⊔ (S ⊓ C) = S from sup_eq_left.mpr inf_le_left]
      _ = S ⊔ C := by rw [hC]
      _ = S ⊔ W := hSC
  have h1 := S.finrank_sup_add_finrank_inf_eq P
  have h2 := S.finrank_sup_add_finrank_inf_eq W
  rw [hSP, hDis.eq_bot, finrank_bot, add_zero] at h1
  exact ⟨P, hPC.trans inf_le_left, hDis, hSP, by omega⟩

/-- Exact minimum rank budget, with feasibility tested before rank. -/
theorem licensed_budget_iff (S L W : Submodule K V) (n : ℕ) :
    (∃ P : Submodule K V, P ≤ L ∧ W ≤ S ⊔ P ∧ finrank K P ≤ n) ↔
      W ≤ S ⊔ L ∧ finrank K W - finrank K (S ⊓ W : Submodule K V) ≤ n := by
  constructor
  · rintro ⟨P, hPL, hWP, hn⟩
    have hs := Submodule.finrank_le_finrank_of_le (sup_le le_sup_left hWP)
    have hd := S.finrank_sup_add_finrank_inf_eq W
    have hb := S.finrank_add_le_finrank_add_finrank P
    exact ⟨hWP.trans (sup_le_sup_left hPL S), by omega⟩
  · rintro ⟨hW, hn⟩
    obtain ⟨P, hPL, _, hSP, hd⟩ := exact_dimension S L W hW
    exact ⟨P, hPL, hSP ▸ le_sup_right, hd ▸ hn⟩

end GSD.B25.LicensedLateRows
