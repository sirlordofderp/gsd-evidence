import Mathlib.Tactic

/-! GC-X1 only: an explicit two-by-four crossed-effect fixture, not a
general minimax formula or a construction for choosing measurements. -/
namespace GSD43.TwoMotifs
open scoped BigOperators

abbrev Pair := Fin 2 × Fin 4
abbrev Train := {p : Pair // p.1 = 0 ∨ p = (1,0) ∨ p = (1,1)}

def p00 : Train := ⟨(0,0),Or.inl rfl⟩
def p01 : Train := ⟨(0,1),Or.inl rfl⟩
def p02 : Train := ⟨(0,2),Or.inl rfl⟩
def p10 : Train := ⟨(1,0),Or.inr (Or.inl rfl)⟩
def p11 : Train := ⟨(1,1),Or.inr (Or.inr rfl)⟩

def query : Pair := (1,2)
def validation : Pair := (1,3)

structure Parameters where
  row : Fin 2 → ℝ
  column : Fin 4 → ℝ
  amp : ℝ

/-- One common row factor, and two named column factors. -/
noncomputable def feature (m : Bool) (p : Pair) : ℝ :=
  (if p.1 = 1 then 1 else 0) *
  (if p.2 = 1 ∨ (m = true ∧ p.2 = 2) then 1 else 0)

noncomputable def value (m : Bool) (w : Parameters) (p : Pair) : ℝ :=
  w.row p.1 - w.column p.2 + w.amp * feature m p

abbrev Report := (Train → ℝ) × ℝ
noncomputable def report (m : Bool) (w : Parameters) : Report :=
  (fun p => value m w p.val, value m w validation)

def zeroBase (t : ℝ) : Parameters := ⟨fun _ => 0, fun _ => 0,t⟩
noncomputable def shown : Report := report false (zeroBase 1)

private theorem col31 : (3 : Fin 4) ≠ 1 := by decide
private theorem col32 : (3 : Fin 4) ≠ 2 := by decide
private theorem col21 : (2 : Fin 4) ≠ 1 := by decide

private theorem features_agree_train (p : Train) : feature false p.val = feature true p.val := by
  rcases p with ⟨⟨i,j⟩,h⟩
  rcases h with hi | hp | hp
  · change i = 0 at hi
    simp [feature,hi]
  · change (i,j) = (1,0) at hp
    simp [feature, Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2]
  · change (i,j) = (1,1) at hp
    simp [feature, Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2]

/-- Neither training nor the validation label separates the motifs with the
same additive effects and amplitude. This holds for every amplitude. -/
theorem complete_reports_agree (w : Parameters) : report false w = report true w := by
  apply Prod.ext
  · funext p
    change value false w p.val = value true w p.val
    unfold value
    rw [features_agree_train]
  · norm_num [col31,col32,col21,report,value,feature,validation]

theorem literal_given_labels :
    (∀ p : Train, shown.1 p = if p.val = (1,1) then 1 else 0) ∧ shown.2 = 0 := by
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    change value false (zeroBase 1) (i,j) = _
    rcases h with hi | hp | hp
    · change i = 0 at hi
      simp [value,zeroBase,feature,hi]
    · change (i,j) = (1,0) at hp
      simp [value,zeroBase,feature, Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2]
    · change (i,j) = (1,1) at hp
      simp [value,zeroBase,feature, Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2]
  · norm_num [col31,col32,col21,shown,report,value,zeroBase,feature,validation]

/-- This formula uses training alone. The base is not assumed known or zero
when inferring a target within a fixed motif. -/
theorem target_from_fixed_motif (m : Bool) (w : Parameters) :
    let y := (report m w).1
    value m w query =
      y p02 + y p10 - y p00 + if m then y p11 - y p10 - y p01 + y p00 else 0 := by
  cases m <;>
    norm_num [col31,col32,col21,report,value,feature,query,p00,p01,p02,p10,p11] <;> ring

theorem within_motif_identified (m : Bool) (u v : Parameters)
    (h : (report m u).1 = (report m v).1) : value m u query = value m v query := by
  rw [target_from_fixed_motif, target_from_fixed_motif, h]

/-- The difference of the two motif columns is killed by the joint training
and validation restriction but not by the target restriction. -/
theorem union_hidden_direction :
    (∀ p : Train, feature false p.val - feature true p.val = 0) ∧
    feature false validation - feature true validation = 0 ∧
    feature false query - feature true query = -1 := by
  exact ⟨fun p => sub_eq_zero.mpr (features_agree_train p),
    by norm_num [col31,col32,col21,feature,validation], by norm_num [col31,col32,col21,feature,query]⟩

/-- Even after granting a coefficient for validation, the target row is not
a linear combination of the observed rows of this two-column motif design. -/
theorem target_not_in_observation_span :
    ¬ ∃ (coef : Train → ℝ) (v : ℝ),
        ∀ a b, a * feature false query + b * feature true query =
          (∑ p, coef p * (a * feature false p.val + b * feature true p.val)) +
            v * (a * feature false validation + b * feature true validation) := by
  rintro ⟨coef,v,h⟩
  have w := h 1 (-1)
  have ⟨ht,hv,hq⟩ := union_hidden_direction
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at w
  simp only [ht,hv,hq,mul_zero,Finset.sum_const_zero,add_zero] at w
  norm_num at w

theorem scaled_query_gap (t : ℝ) :
    value false (zeroBase t) query = 0 ∧ value true (zeroBase t) query = t := by
  norm_num [col31,col32,col21,value,zeroBase,feature,query]

/-- Arbitrary additive effects add no other target value at this transcript. -/
theorem attainable_target_values (z : ℝ) :
    (∃ m w, report m w = shown ∧ value m w query = z) ↔ z = 0 ∨ z = 1 := by
  constructor
  · rintro ⟨m,w,h,e⟩
    have fit : report m (zeroBase 1) = shown := by
      cases m
      · rfl
      · exact (complete_reports_agree _).symm
    have he := within_motif_identified m w (zeroBase 1) (congrArg Prod.fst (h.trans fit.symm))
    cases m
    · exact Or.inl (e.symm.trans (he.trans (scaled_query_gap 1).1))
    · exact Or.inr (e.symm.trans (he.trans (scaled_query_gap 1).2))
  · rintro (rfl|rfl)
    · exact ⟨false,zeroBase 1,rfl,(scaled_query_gap 1).1⟩
    · exact ⟨true,zeroBase 1,(complete_reports_agree _).symm,(scaled_query_gap 1).2⟩

noncomputable def worst (z : ℝ) := max |z| |z - 1|

theorem worst_is_exact (z R : ℝ) :
    (∀ m w, report m w = shown → |z - value m w query| ≤ R) ↔ worst z ≤ R := by
  rw [worst,max_le_iff]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa only [(scaled_query_gap 1).1,sub_zero] using h false (zeroBase 1) rfl
    · simpa only [(scaled_query_gap 1).2] using h true (zeroBase 1) (complete_reports_agree _).symm
  · rintro ⟨h0,h1⟩ m w hw
    rcases (attainable_target_values _).mp ⟨m,w,hw,rfl⟩ with q | q
    · simpa only [q,sub_zero] using h0
    · simpa only [q] using h1

theorem exact_midpoint (z : ℝ) :
    (1:ℝ)/2 ≤ worst z ∧ (worst z = 1/2 ↔ z = 1/2) := by
  have h0 : z ≤ worst z := (le_abs_self z).trans (le_max_left _ _)
  have h1 : 1 - z ≤ worst z := by
    have h := (neg_le_abs (z - 1)).trans (le_max_right |z| |z-1|)
    linarith [show max |z| |z-1| = worst z from rfl]
  refine ⟨by linarith, fun h => by linarith, ?_⟩
  rintro rfl
  norm_num [col31,col32,col21,worst,abs_of_nonneg,abs_of_nonpos]

theorem fitting_worst_error (m : Bool) (w : Parameters) (h : report m w = shown) :
    worst (value m w query) = 1 := by
  rcases (attainable_target_values _).mp ⟨m,w,h,rfl⟩ with q | q <;> rw [q] <;> norm_num [col31,col32,col21,worst]

/-- Even an unrestricted scalar prediction using *both* training and
validation has no uniform finite error bound when amplitude is unrestricted. -/
theorem all_reports_unbounded (predict : Report → ℝ) (B : ℝ) :
    ∃ m t, B < |predict (report m (zeroBase t)) - value m (zeroBase t) query| := by
  let t := 2*|B|+2
  let z := predict (report false (zeroBase t))
  have ht : 2*B < t := by dsimp [t]; linarith [le_abs_self B]
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htgap : t ≤ |z| + |z-t| := by
    calc
      t = |z + -(z-t)| := by rw [show z + -(z-t) = t by ring, abs_of_nonneg ht0]
      _ ≤ _ := by simpa only [abs_neg] using abs_add z (-(z-t))
  by_cases hb : B < |z|
  · exact ⟨false,t,by simpa only [(scaled_query_gap t).1,sub_zero] using hb⟩
  · refine ⟨true,t,?_⟩
    rw [← complete_reports_agree, (scaled_query_gap t).2]
    change B < |z-t|
    linarith

end GSD43.TwoMotifs
