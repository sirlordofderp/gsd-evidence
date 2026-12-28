import Mathlib.LinearAlgebra.FiniteDimensional
import Lean.Elab.Tactic.Omega

/- C51/G3: row spaces of supplied linear task menus. The variables
q and h count dimensions, not program costs. Adding a late probe space
of dimension q means q basis rows can each be licensed as one probe. -/
namespace GSD.B23.TwoMenus

open Module FiniteDimensional

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem inside_complement {C W : Submodule K V} (h : C ≤ W) :
    ∃ E : Submodule K V, E ≤ W ∧ Disjoint C E ∧ C ⊔ E = W := by
  obtain ⟨P, hP⟩ := C.exists_isCompl
  refine ⟨W ⊓ P, inf_le_left, hP.disjoint.mono_right inf_le_right, ?_⟩
  rw [sup_comm, inf_sup_assoc_of_le P h, sup_comm P, hP.sup_eq_top, inf_top_eq]

theorem subspace_of_rank {W : Submodule K V} {d : ℕ} (hd : d ≤ finrank K W) :
    ∃ A : Submodule K V, A ≤ W ∧ finrank K A = d := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hd
  let t : Fin d → V := W.subtype ∘ v
  have ht : LinearIndependent K t := hv.map' _ W.ker_subtype
  refine ⟨Submodule.span K (Set.range t), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (v j).property
  · simpa using (finrank_span_eq_card ht)

theorem extend_to_rank {C W : Submodule K V} {d : ℕ} (h : C ≤ W)
    (hc : finrank K C ≤ d) (hw : d ≤ finrank K W) :
    ∃ A : Submodule K V, C ≤ A ∧ A ≤ W ∧ finrank K A = d := by
  obtain ⟨E, he, hd, hsum⟩ := inside_complement h
  have hE := C.finrank_sup_add_finrank_inf_eq E
  rw [hsum, hd.eq_bot, finrank_bot, add_zero] at hE
  obtain ⟨B, hBE, hB⟩ := subspace_of_rank (W := E) (d := d - finrank K C) (by omega)
  have hdis := hd.mono_right hBE
  have hdim := C.finrank_sup_add_finrank_inf_eq B
  rw [hdis.eq_bot, finrank_bot, add_zero, hB] at hdim
  exact ⟨C ⊔ B, le_sup_left, sup_le h (hBE.trans he), by omega⟩

/-- Exact minimum number of separately licensed, nonadaptive late row
queries needed to span W together with retained rows S. -/
theorem late_rank_iff (S W : Submodule K V) (q : ℕ) :
    (∃ L : Submodule K V, finrank K L ≤ q ∧ W ≤ S ⊔ L) ↔
      finrank K W - finrank K (S ⊓ W : Submodule K V) ≤ q := by
  have hdim := S.finrank_sup_add_finrank_inf_eq W
  constructor
  · rintro ⟨L, hL, hW⟩
    have h1 := Submodule.finrank_le_finrank_of_le (sup_le le_sup_left hW)
    have h2 := S.finrank_add_le_finrank_add_finrank L
    omega
  · intro hq
    obtain ⟨E, _, hd, hsum⟩ := inside_complement (C := S ⊓ W) (W := W) inf_le_right
    have he := (S ⊓ W).finrank_sup_add_finrank_inf_eq E
    rw [hsum, hd.eq_bot, finrank_bot, add_zero] at he
    exact ⟨E, by omega, hsum ▸ sup_le_sup_right inf_le_left E⟩

/-- Fit retained row-space intersections of sizes at least a, b.
The cap is exact; common rows are charged once. -/
theorem two_menu_cache_iff (W₁ W₂ : Submodule K V) (a b h : ℕ)
    (ha : a ≤ finrank K W₁) (hb : b ≤ finrank K W₂) :
    (∃ S : Submodule K V, finrank K S ≤ h ∧
      a ≤ finrank K (S ⊓ W₁ : Submodule K V) ∧
      b ≤ finrank K (S ⊓ W₂ : Submodule K V)) ↔
    a + b - min (finrank K (W₁ ⊓ W₂ : Submodule K V)) (min a b) ≤ h := by
  let k := finrank K (W₁ ⊓ W₂ : Submodule K V)
  let c := min k (min a b)
  change _ ↔ a + b - c ≤ h
  constructor
  · rintro ⟨S, hS, hSa, hSb⟩
    obtain ⟨A, hA, hAd⟩ := subspace_of_rank hSa
    obtain ⟨B, hB, hBd⟩ := subspace_of_rank hSb
    have hAS := hA.trans inf_le_left
    have hBS := hB.trans inf_le_left
    have hAW := hA.trans inf_le_right
    have hBW := hB.trans inf_le_right
    have htop := (Submodule.finrank_le_finrank_of_le (sup_le hAS hBS)).trans hS
    have hiK : finrank K (A ⊓ B : Submodule K V) ≤ k :=
      Submodule.finrank_le_finrank_of_le (inf_le_inf hAW hBW)
    have hiA : finrank K (A ⊓ B : Submodule K V) ≤ a :=
      (Submodule.finrank_le_finrank_of_le inf_le_left).trans_eq hAd
    have hiB : finrank K (A ⊓ B : Submodule K V) ≤ b :=
      (Submodule.finrank_le_finrank_of_le inf_le_right).trans_eq hBd
    have hi : finrank K (A ⊓ B : Submodule K V) ≤ c := le_min hiK (le_min hiA hiB)
    have hd := A.finrank_sup_add_finrank_inf_eq B
    omega
  · intro hcap
    obtain ⟨C, hCW, hC⟩ := subspace_of_rank (W := W₁ ⊓ W₂) (d := c) (min_le_left _ _)
    have hca : c ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    have hcb : c ≤ b := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨A, hCA, hA, hAd⟩ := extend_to_rank (hCW.trans inf_le_left) (hC ▸ hca) ha
    obtain ⟨B, hCB, hB, hBd⟩ := extend_to_rank (hCW.trans inf_le_right) (hC ▸ hcb) hb
    have hcAB : c ≤ finrank K (A ⊓ B : Submodule K V) :=
      hC.symm.trans_le (Submodule.finrank_le_finrank_of_le (le_inf hCA hCB))
    have hd := A.finrank_sup_add_finrank_inf_eq B
    refine ⟨A ⊔ B, by omega, ?_, ?_⟩
    · exact hAd.symm.trans_le (Submodule.finrank_le_finrank_of_le (le_inf le_sup_left hA))
    · exact hBd.symm.trans_le (Submodule.finrank_le_finrank_of_le (le_inf le_sup_right hB))

/-- Direct form of the two-branch formula with a late row cap q. -/
theorem two_menu_probe_iff (W₁ W₂ : Submodule K V) (h q : ℕ) :
    (∃ S : Submodule K V, finrank K S ≤ h ∧
      (∃ L : Submodule K V, finrank K L ≤ q ∧ W₁ ≤ S ⊔ L) ∧
      (∃ L : Submodule K V, finrank K L ≤ q ∧ W₂ ≤ S ⊔ L)) ↔
    (finrank K W₁ - q) + (finrank K W₂ - q) -
      min (finrank K (W₁ ⊓ W₂ : Submodule K V))
        (min (finrank K W₁ - q) (finrank K W₂ - q)) ≤ h := by
  rw [← two_menu_cache_iff W₁ W₂ _ _ h (Nat.sub_le _ _) (Nat.sub_le _ _)]
  constructor
  · rintro ⟨S, hS, h1, h2⟩
    have h1 := (late_rank_iff S W₁ q).mp h1
    have h2 := (late_rank_iff S W₂ q).mp h2
    exact ⟨S, hS, by omega, by omega⟩
  · rintro ⟨S, hS, h1, h2⟩
    exact ⟨S, hS, (late_rank_iff S W₁ q).mpr (by omega), (late_rank_iff S W₂ q).mpr (by omega)⟩

end GSD.B23.TwoMenus
