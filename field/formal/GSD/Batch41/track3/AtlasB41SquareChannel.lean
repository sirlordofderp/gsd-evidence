import MathlibCycleNonnegativeRank
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Powerset

/-! BRG-012, rational classical portion only. A single sampled channel, a
known source, one stochastic decoder. No PSD or quantum claim here. -/
namespace GSD41.SquareChannel
open scoped BigOperators
open UCFH.Wave76 UCFH.Wave77 FiniteDimensional

private def a : Fin 4 → ℚ := ![1,-1,-1,1]
private def b : Fin 4 → ℚ := ![1,1,-1,-1]

/-- Literal Atlas order, with sign-pairs (++), (-+), (--), (+-). -/
def square (i : Fin 4) : Fin 4 → ℚ :=
  ![(1+a i)/4,(1+b i)/4,(1-a i)/4,(1-b i)/4]

theorem square_eq_cycle : square = cycleChannel := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [square,a,b,cycleChannel, Fin.ext_iff, Fin.val_add]

private def dirs : Fin 3 → Fin 4 → ℚ :=
  ![![1,1,1,1], ![1,0,-1,0], ![0,1,0,-1]]

private theorem square_expand (i : Fin 4) :
    square i = (1/4 : ℚ) • dirs 0 + (a i/4) • dirs 1 + (b i/4) • dirs 2 := by
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [square,a,b,dirs,cycleChannel, Fin.ext_iff, Fin.val_add, Fin.sum_univ_succ, channelProduct, Pi.smul_apply, smul_eq_mul]

private theorem direction_combinations :
    dirs 0 = (2 : ℚ) • (square 0 + square 2) ∧
    dirs 1 = (2 : ℚ) • (square 0 - square 1) ∧
    dirs 2 = (2 : ℚ) • (square 1 - square 2) := by
  refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;> norm_num [square,a,b,dirs, Pi.smul_apply, smul_eq_mul]

private theorem independent_dirs : LinearIndependent ℚ dirs := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp [Fin.sum_univ_succ, dirs, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  intro j
  fin_cases j
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith

theorem square_row_dimension :
    finrank ℚ (Submodule.span ℚ (Set.range square)) = 3 := by
  have span_eq : Submodule.span ℚ (Set.range square) = Submodule.span ℚ (Set.range dirs) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i,rfl⟩
      rw [square_expand]
      have hd (j : Fin 3) : dirs j ∈ Submodule.span ℚ (Set.range dirs) :=
        Submodule.subset_span ⟨j,rfl⟩
      exact add_mem (add_mem (Submodule.smul_mem _ _ (hd 0))
        (Submodule.smul_mem _ _ (hd 1))) (Submodule.smul_mem _ _ (hd 2))
    · rintro _ ⟨i,rfl⟩
      have hs (j : Fin 4) : square j ∈ Submodule.span ℚ (Set.range square) :=
        Submodule.subset_span ⟨j,rfl⟩
      obtain ⟨h0,h1,h2⟩ := direction_combinations
      fin_cases i
      · change dirs 0 ∈ Submodule.span ℚ (Set.range square)
        rw [h0]; exact Submodule.smul_mem _ _ (add_mem (hs 0) (hs 2))
      · change dirs 1 ∈ Submodule.span ℚ (Set.range square)
        rw [h1]; exact Submodule.smul_mem _ _ (sub_mem (hs 0) (hs 1))
      · change dirs 2 ∈ Submodule.span ℚ (Set.range square)
        rw [h2]; exact Submodule.smul_mem _ _ (sub_mem (hs 1) (hs 2))
  rw [span_eq, finrank_span_eq_card independent_dirs, Fintype.card_fin]

theorem square_signed_upper :
    ∃ E : Fin 4 → Fin 3 → ℚ, ∃ D : Fin 3 → Fin 4 → ℚ,
      ∀ x y, square x y = channelProduct E D x y := by
  refine ⟨fun i => ![1/4,a i/4,b i/4],dirs,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [square,a,b,dirs,cycleChannel, Fin.ext_iff, Fin.val_add, Fin.sum_univ_succ, channelProduct, Pi.smul_apply, smul_eq_mul]

theorem square_signed_lower {L : Type} [Fintype L]
    (E : Fin 4 → L → ℚ) (D : L → Fin 4 → ℚ)
    (h : ∀ x y, square x y = channelProduct E D x y) :
    3 ≤ Fintype.card L := by
  have inc : Submodule.span ℚ (Set.range square) ≤ Submodule.span ℚ (Set.range D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : square i = ∑ l, E i l • D l := by
      funext j
      simpa [channelProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h i j
    rw [he]
    exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,rfl⟩))
  rw [← square_row_dimension]
  exact (Submodule.finrank_mono inc).trans (finrank_range_le_card D)

theorem square_classical_lower {L : Type} [Fintype L]
    (E : Fin 4 → L → ℚ) (D : L → Fin 4 → ℚ)
    (hE : ∀ x l, 0 ≤ E x l) (hD : ∀ l y, 0 ≤ D l y)
    (h : ∀ x y, square x y = channelProduct E D x y) :
    4 ≤ Fintype.card L := by
  exact cycle_latent_lower E D hE hD (by simpa only [square_eq_cycle] using h)

theorem square_classical_upper :
    ∃ E : Fin 4 → Fin 4 → ℚ, ∃ D : Fin 4 → Fin 4 → ℚ,
      RowStochastic E ∧ RowStochastic D ∧
        ∀ x y, square x y = channelProduct E D x y := by
  refine ⟨directEncoder,square,?_⟩
  rw [square_eq_cycle]
  exact cycle_upper

theorem nonnegative_iff_stochastic {X Y L : Type} [Fintype Y] [Fintype L]
    [DecidableEq Y] (y₀ : Y) (M : X → Y → ℚ) (hM : RowStochastic M) :
    (∃ E : X → L → ℚ, ∃ D : L → Y → ℚ, (∀ x i, 0 ≤ E x i) ∧ (∀ i y, 0 ≤ D i y) ∧
      ∀ x y, M x y = channelProduct E D x y) ↔
    (∃ E : X → L → ℚ, ∃ D : L → Y → ℚ, RowStochastic E ∧ RowStochastic D ∧
      ∀ x y, M x y = channelProduct E D x y) := by
  constructor
  · rintro ⟨E,D,hE,hD,fac⟩
    exact normalize_factorization y₀ M E D hM hE hD fac
  · rintro ⟨E,D,hE,hD,fac⟩
    exact ⟨E,D,hE.1,hD.1,fac⟩

private theorem square_pos_iff (i j : Fin 4) :
    0 < square i j ↔ j = i ∨ j = i + 1 := by
  rw [square_eq_cycle, cycleChannel]
  split <;> simp_all

theorem square_support_edges :
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => 0 < square ij.1 ij.2)).card = 8 := by
  have h := Finset.filter_congr (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
    (fun ij _ => square_pos_iff ij.1 ij.2)
  rw [h]
  decide

set_option maxRecDepth 4096 in
theorem square_rectangles_two :
    ∀ S T : Finset (Fin 4), (∀ i ∈ S, ∀ j ∈ T, 0 < square i j) → S.card * T.card ≤ 2 := by
  simp_rw [square_pos_iff]
  decide

end GSD41.SquareChannel
