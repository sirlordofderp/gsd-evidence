import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-! A deterministic phase advance followed by one Bernoulli readout.
Columns are initial phases; rows are (waiting period, terminal outcome).
The period can be reduced modulo the ring size. -/
namespace GSD40.CyclicTerminal

open Real FiniteDimensional
open scoped Matrix

noncomputable def θ (N : ℕ) : ℝ := 2 * π / N
noncomputable def outcome (N x t : ℕ) (yes : Bool) : ℝ :=
  let p := (1 + cos ((x : ℝ) * θ N + (t : ℝ) * θ N)) / 2
  if yes then p else 1 - p

noncomputable def table (N : ℕ) : Matrix (Fin N × Bool) (Fin N) ℝ :=
  fun t x => outcome N x.val t.1.val t.2

theorem period (N x t : ℕ) (hN : 0 < N) (b : Bool) :
    outcome N x (t + N) b = outcome N x t b := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have h : (x : ℝ) * θ N + ((t + N : ℕ) : ℝ) * θ N =
      (x : ℝ) * θ N + (t : ℝ) * θ N + 2 * π := by
    unfold θ
    push_cast
    field_simp
    ring
  simp only [outcome, h, cos_add_two_pi]

private abbrev Triple := ℝ × ℝ × ℝ

private noncomputable def features (N : ℕ) (x : Fin N) : Triple :=
  (1,cos ((x.val : ℝ) * θ N),sin ((x.val : ℝ) * θ N))

private noncomputable def read (N : ℕ) : Triple →ₗ[ℝ] ((Fin N × Bool) → ℝ) where
  toFun a t :=
    let mode := a.2.1 * cos ((t.1.val : ℝ) * θ N) - a.2.2 * sin ((t.1.val : ℝ) * θ N)
    if t.2 then (a.1 + mode) / 2 else (a.1 - mode) / 2
  map_add' a b := by
    funext t
    rcases t with ⟨t,b'⟩
    cases b' <;> simp <;> ring
  map_smul' c a := by
    funext t
    rcases t with ⟨t,b⟩
    cases b <;> simp <;> ring

private theorem tableFeatures (N : ℕ) (x : Fin N) :
    (table N)ᵀ x = read N (features N x) := by
  funext t
  rcases t with ⟨t,b⟩
  cases b
  · simp [table, outcome, read, features, cos_add]; ring
  · simp [table, outcome, read, features, cos_add]

private theorem theta_range {N : ℕ} (h : 3 ≤ N) : 0 < θ N ∧ θ N < π := by
  have h2 : (2 : ℝ) < N := by exact_mod_cast (show 2 < N by omega)
  exact ⟨div_pos (by positivity) (by linarith),
    (div_lt_iff (by linarith : (0 : ℝ) < N)).mpr (by nlinarith [mul_pos pi_pos (sub_pos.mpr h2)])⟩

private theorem read_injective {N : ℕ} (h : 3 ≤ N) :
    Function.Injective (read N) := by
  let z : Fin N := ⟨0, by omega⟩
  let u : Fin N := ⟨1, by omega⟩
  have sn := (sin_pos_of_pos_of_lt_pi (theta_range h).1 (theta_range h).2).ne'
  rintro ⟨a,b,c⟩ ⟨d,e,g⟩ eq
  have e0 := congrFun eq (z,true)
  have e1 := congrFun eq (z,false)
  have e2 := congrFun eq (u,true)
  simp [read, z] at e0 e1
  simp [read, u] at e2
  have ad : a = d := by linarith
  have be : b = e := by linarith
  subst d
  subst e
  have cg : (c-g) * sin (θ N) = 0 := by linarith
  have cg' := sub_eq_zero.mp ((mul_eq_zero.mp cg).resolve_right sn)
  subst g
  rfl

private theorem feature_span_top {N : ℕ} (h : 3 ≤ N) :
    Submodule.span ℝ (Set.range (features N)) = ⊤ := by
  let z : Fin N := ⟨0,by omega⟩
  let u : Fin N := ⟨1,by omega⟩
  let v : Fin N := ⟨N-1,by omega⟩
  let S := Submodule.span ℝ (Set.range (features N))
  let c := cos (θ N)
  let s := sin (θ N)
  have hs : s ≠ 0 := (sin_pos_of_pos_of_lt_pi (theta_range h).1 (theta_range h).2).ne'
  have hc0 : c < 1 := by
    simpa [c] using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (theta_range h).2.le (theta_range h).1
  have hc : 1-c ≠ 0 := (sub_pos.mpr hc0).ne'
  have el : (((N-1 : ℕ) : ℝ) * θ N) = 2*π-θ N := by
    have ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    unfold θ
    push_cast
    field_simp
    ring
  have fz : ((1,1,0) : Triple) ∈ S := by
    simpa [features,z] using (Submodule.subset_span (Set.mem_range_self z) : features N z ∈ S)
  have fu : ((1,c,s) : Triple) ∈ S := by
    simpa [features,u,c,s] using (Submodule.subset_span (Set.mem_range_self u) : features N u ∈ S)
  have fv : ((1,c,-s) : Triple) ∈ S := by
    simpa [features,v,el,c,s,cos_two_pi_sub,sin_two_pi_sub] using
      (Submodule.subset_span (Set.mem_range_self v) : features N v ∈ S)
  have hz3 : ((0,0,1) : Triple) ∈ S := by
    have mem := S.smul_mem (1/(2*s)) (S.sub_mem fu fv)
    convert mem using 1
    ext; all_goals simp [smul_eq_mul]
    field_simp [hs]; ring
  have hz2 : ((0,1,0) : Triple) ∈ S := by
    have mem := S.smul_mem (1/(1-c)) (S.sub_mem fz (S.smul_mem (1/2) (S.add_mem fu fv)))
    convert mem using 1
    ext; all_goals norm_num [smul_eq_mul,hc]
    rw [show 1 - (1 : ℝ) / 2 * (c + c) = 1 - c by ring, inv_mul_cancel hc]
  have hz1 : ((1,0,0) : Triple) ∈ S := by
    convert S.sub_mem fz hz2 using 1
    norm_num
  apply top_unique
  rintro ⟨a,b,d⟩ _
  convert S.add_mem (S.add_mem (S.smul_mem a hz1) (S.smul_mem b hz2)) (S.smul_mem d hz3) using 1
  ext <;> simp [smul_eq_mul]

theorem rank_large {N : ℕ} (h : 3 ≤ N) : (table N).rank = 3 := by
  have span : Submodule.span ℝ (Set.range (table N)ᵀ) =
      (Submodule.span ℝ (Set.range (features N))).map (read N) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨features N x, Set.mem_range_self x,(tableFeatures N x).symm⟩
    · rintro ⟨v,⟨x,rfl⟩,rfl⟩
      exact ⟨x,tableFeatures N x⟩
  rw [Matrix.rank_eq_finrank_span_cols,span,feature_span_top h,Submodule.map_top,
    LinearMap.finrank_range_of_inj (read_injective h)]
  simp [Triple,finrank_prod]

theorem rank_one : (table 1).rank = 1 := by
  have inj : Function.Injective (table 1).mulVecLin := by
    intro a b eq
    funext i
    have e := congrFun eq ((0 : Fin 1),true)
    fin_cases i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_one,
      table,outcome] using e
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj]
  simp [finrank_pi]

theorem rank_two : (table 2).rank = 2 := by
  have angle : θ 2 = π := by unfold θ; norm_num
  have inj : Function.Injective (table 2).mulVecLin := by
    intro a b eq
    funext i
    have e := congrFun eq (i,true)
    fin_cases i <;>
      norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two,
        table, outcome, angle, ← two_mul, cos_two_pi] at e ⊢
    all_goals assumption
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj]
  simp [finrank_pi]


/-- A linear mass functional is 1 on every pure phase response. The corresponding
affine-hull direction measures normalized probability mixtures, not linear rank. -/
theorem normalized_dimension {N : ℕ} (hN : 0 < N) :
    finrank ℝ (affineSpan ℝ (Set.range (table N)ᵀ)).direction + 1 = (table N).rank := by
  let z : Fin N := ⟨0,hN⟩
  let p := (table N)ᵀ
  let W := ((Fin N × Bool) → ℝ)
  let mass : W →ₗ[ℝ] ℝ :=
    { toFun := fun v => v (z,true) + v (z,false)
      map_add' := by
        intro v w
        change (v (z,true) + w (z,true)) + (v (z,false) + w (z,false)) =
          (v (z,true) + v (z,false)) + (w (z,true) + w (z,false))
        ring
      map_smul' := by
        intro a v
        change a * v (z,true) + a * v (z,false) = a * (v (z,true) + v (z,false))
        ring }
  have massOne (x : Fin N) : mass (p x) = 1 := by
    change outcome N x.val z.val true + outcome N x.val z.val false = 1
    simp [outcome]
  let D : Submodule ℝ W := (affineSpan ℝ (Set.range p)).direction
  let L : Submodule ℝ W := Submodule.span ℝ (Set.range p)
  let C : Submodule ℝ W := ℝ ∙ p z
  have dmem (i : Fin N) : p i - p z ∈ D := by
    change p i - p z ∈ (affineSpan ℝ (Set.range p)).direction
    rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p z]
    exact Submodule.subset_span ⟨i,rfl⟩
  have split : L = D ⊔ C := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_sup.mpr ⟨p i-p z,dmem i,p z,Submodule.mem_span_singleton_self _,sub_add_cancel _ _⟩
    · apply sup_le
      · change (affineSpan ℝ (Set.range p)).direction ≤ L
        rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p z]
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact L.sub_mem (Submodule.subset_span (Set.mem_range_self i)) (Submodule.subset_span (Set.mem_range_self z))
      · apply Submodule.span_le.mpr
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        exact hx ▸ Submodule.subset_span (Set.mem_range_self z)
  have zeros : D ≤ LinearMap.ker mass := by
    change (affineSpan ℝ (Set.range p)).direction ≤ LinearMap.ker mass
    rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p z]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change p i - p z ∈ LinearMap.ker mass
    rw [LinearMap.mem_ker, map_sub, massOne, massOne, sub_self]
  have disj : Disjoint D C := by
    apply Submodule.disjoint_def.mpr
    intro v hv1 hv2
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv2
    have h := LinearMap.mem_ker.mp (zeros hv1)
    rw [map_smul, massOne, smul_eq_mul, mul_one] at h
    rw [h,zero_smul]
  have cn : p z ≠ 0 := by
    intro k
    have k' := massOne z
    rw [k,map_zero] at k'
    exact zero_ne_one k'
  have dimC : finrank ℝ C = 1 := finrank_span_singleton cn
  have dims := Submodule.finrank_sup_add_finrank_inf_eq D C
  rw [disj.eq_bot, finrank_bot, add_zero, dimC, ← split] at dims
  rw [Matrix.rank_eq_finrank_span_cols]
  exact dims.symm

end GSD40.CyclicTerminal
