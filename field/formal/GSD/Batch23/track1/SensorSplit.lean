import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite

/- Canonical T030, population adaptation test (line 349).
   Convex hull membership is represented by finitely supported probability
   vectors on the supplied finite history set. -/
noncomputable section
open scoped BigOperators
open Finset
namespace GSD23.SensorSplit

variable {I J : Type*} [Fintype I]

def Prior (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def avg (p f : I → ℝ) : ℝ := ∑ i, p i * f i

def impure (p v : I → ℝ) : Prop := ∃ i, 0 < p i ∧ v i ≠ avg p v

def covariance (p v f : I → ℝ) : ℝ := avg p (fun i => (v i - avg p v) * f i)

def var (p f : I → ℝ) : ℝ := avg p (fun i => (f i - avg p f)^2)

def score (p v f : I → ℝ) (a b : ℝ) : ℝ :=
  avg p (fun i => (v i - (a + b * f i))^2)

/-- Equal points in convex hulls on strictly opposite sides of a response cut. -/
def overlap (v : I → ℝ) (g : I → J → ℝ) (c : ℝ) : Prop :=
  ∃ l r : I → ℝ, Prior l ∧ Prior r ∧
    (∀ i, l i ≠ 0 → v i < c) ∧ (∀ i, r i ≠ 0 → c < v i) ∧
    ∀ j, avg l (fun i => g i j) = avg r (fun i => g i j)

private theorem center_sum {p v : I → ℝ} (hp : Prior p) :
    avg p (fun i => v i - avg p v) = 0 := by
  unfold avg at *
  rw [show (∑ i, p i * (v i - ∑ k, p k * v k)) =
      (∑ i, p i * v i) - (∑ i, p i) * (∑ k, p k * v k) by
        simp_rw [mul_sub, sum_sub_distrib, sum_mul]]
  rw [hp.2, one_mul, sub_self]

private theorem sum_nonneg_of_pos {f : I → ℝ} (h : ∀ i, 0 ≤ f i)
    (w : ∃ i, 0 < f i) : 0 < ∑ i, f i := by
  obtain ⟨i, hi⟩ := w
  exact hi.trans_le (Finset.single_le_sum (fun j _ => h j) (mem_univ i))

/-- A stalled impure population gives equal convex averages at its mean cut.
    Values exactly equal to the mean have zero weight in both combinations. -/
theorem stalled_has_overlap {p v : I → ℝ} {g : I → J → ℝ} (hp : Prior p)
    (hi : impure p v) (hz : ∀ j, covariance p v (fun i => g i j) = 0) :
    overlap v g (avg p v) := by
  let c := avg p v
  let lo := fun i => p i * max (c - v i) 0
  let hiw := fun i => p i * max (v i - c) 0
  have hlo (i) : 0 ≤ lo i := mul_nonneg (hp.1 i) (le_max_right _ _)
  have hhi (i) : 0 ≤ hiw i := mul_nonneg (hp.1 i) (le_max_right _ _)
  have hed (i) : p i * (v i - c) = hiw i - lo i := by
    dsimp [hiw,lo]
    rcases le_total (v i) c with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have eqm : (∑ i, lo i) = ∑ i, hiw i := by
    have h := center_sum (v:=v) hp
    change (∑ i, p i * (v i - c)) = 0 at h
    simp_rw [hed,sum_sub_distrib] at h
    linarith
  have pos : 0 < ∑ i, lo i := by
    obtain ⟨i, hpi, hvi⟩ := hi
    rcases lt_or_gt_of_ne hvi with h | h
    · refine sum_nonneg_of_pos hlo ⟨i,mul_pos hpi ?_⟩
      exact (sub_pos.mpr h).trans_le (le_max_left _ _)
    · rw [eqm]
      refine sum_nonneg_of_pos hhi ⟨i,mul_pos hpi ?_⟩
      exact (sub_pos.mpr h).trans_le (le_max_left _ _)
  let A := ∑ i, lo i
  have hA : 0 < A := pos
  have hB : (∑ i, hiw i) = A := eqm.symm
  have lm : Prior (fun i => lo i / A) := by
    refine ⟨fun i => div_nonneg (hlo i) hA.le,?_⟩
    rw [← Finset.sum_div]
    exact div_self hA.ne'
  have rm : Prior (fun i => hiw i / A) := by
    refine ⟨fun i => div_nonneg (hhi i) hA.le,?_⟩
    rw [← Finset.sum_div,hB,div_self hA.ne']
  refine ⟨_,_,lm,rm,?_,?_,?_⟩
  · intro i hn
    by_contra! h
    have hzero : lo i = 0 := by simp [lo,max_eq_right (sub_nonpos.mpr h)]
    simp [hzero] at hn
  · intro i hn
    by_contra! h
    have hzero : hiw i = 0 := by simp [hiw,max_eq_right (sub_nonpos.mpr h)]
    simp [hzero] at hn
  · intro j
    have hh := hz j
    unfold covariance avg at hh
    change (∑ i, p i * ((v i - c) * g i j)) = 0 at hh
    have hx (i) : p i * ((v i - c) * g i j) = hiw i * g i j - lo i * g i j := by
      rw [← mul_assoc,hed,sub_mul]
    simp_rw [hx, sum_sub_distrib] at hh
    have hh' : (∑ i, lo i * g i j) = ∑ i, hiw i * g i j := by linarith
    unfold avg
    simp_rw [div_mul_eq_mul_div,← Finset.sum_div,hh']

/-- A shared convex hull point constructs an impure prior, with every sensor
    covariance exactly zero. Both combinations are divided by their distance
    from the cut and jointly normalized. -/
theorem overlap_has_stall {v : I → ℝ} {g : I → J → ℝ} {c : ℝ}
    (h : overlap v g c) :
    ∃ p : I → ℝ, Prior p ∧ impure p v ∧ avg p v = c ∧
      ∀ j, covariance p v (fun i => g i j) = 0 := by
  obtain ⟨l,r,hl,hr,hleft,hright,hg⟩ := h
  let q := fun i => l i / (c-v i) + r i / (v i-c)
  have signed (i) : q i * (v i-c) = r i - l i := by
    by_cases hcv : v i = c
    · have hL : l i = 0 := by by_contra hl'; exact (ne_of_lt (hleft i hl')) hcv
      have hR : r i = 0 := by by_contra hr'; exact (ne_of_gt (hright i hr')) hcv
      simp [q,hL,hR]
    · have h1 : v i-c ≠ 0 := sub_ne_zero.mpr hcv
      have h2 : c-v i ≠ 0 := sub_ne_zero.mpr (Ne.symm hcv)
      dsimp [q]
      rw [add_mul,div_mul_cancel₀ _ h1]
      rw [show v i-c = -(c-v i) by ring,mul_neg,div_mul_cancel₀ _ h2]
      ring
  have qn (i) : 0 ≤ q i := by
    dsimp [q]
    apply add_nonneg
    · by_cases hd : l i = 0
      · simp [hd]
      · exact div_nonneg (hl.1 i) (sub_nonneg.mpr (hleft i hd).le)
    · by_cases hd : r i = 0
      · simp [hd]
      · exact div_nonneg (hr.1 i) (sub_nonneg.mpr (hright i hd).le)
  have wp : ∃ i, 0 < l i := by
    by_contra! hn
    have z (i) : l i = 0 := le_antisymm (hn i) (hl.1 i)
    have h := hl.2
    simp [z] at h
  obtain ⟨w, hw⟩ := wp
  have hwc := hleft w hw.ne'
  have hwq : 0 < q w := by
    dsimp [q]
    have hzero : r w = 0 := by by_contra hh; exact (lt_asymm hwc (hright w hh))
    simp only [hzero,zero_div,add_zero]
    exact div_pos hw (sub_pos.mpr hwc)
  let C := ∑ i, q i
  have hC : 0 < C := sum_nonneg_of_pos qn ⟨w,hwq⟩
  let p := fun i => q i / C
  have hp : Prior p := by
    refine ⟨fun i => div_nonneg (qn i) hC.le,?_⟩
    change ∑ i, q i / C = 1
    rw [← Finset.sum_div, div_self hC.ne']
  have ps (i) : p i * (v i - c) = (r i - l i)/C := by
    dsimp [p]
    rw [div_mul_eq_mul_div,signed]
  have hc : avg p v = c := by
    have hz : (∑ i, p i * (v i-c)) = 0 := by
      simp_rw [ps,← Finset.sum_div,sum_sub_distrib,hl.2,hr.2,sub_self,zero_div]
    simp_rw [mul_sub,sum_sub_distrib, ← sum_mul,hp.2,one_mul] at hz
    exact sub_eq_zero.mp hz
  refine ⟨p,hp,⟨w,div_pos hwq hC,?_⟩,hc,?_⟩
  · rw [hc]; exact ne_of_lt hwc
  · intro j
    unfold covariance
    rw [hc]
    have hterm (i) : p i * ((v i-c)*g i j) = (r i*g i j-l i*g i j)/C := by
      rw [← mul_assoc,ps,div_mul_eq_mul_div,sub_mul]
    unfold avg at *
    simp_rw [hterm,← Finset.sum_div,sum_sub_distrib,← hg j,sub_self,zero_div]

/-- Any overlap with ties at the cut persists after moving the cut into an
    actual gap of the finite response levels. -/
theorem overlap_moves_to_gap {v : I → ℝ} {g : I → J → ℝ} {c : ℝ}
    (h : overlap v g c) : ∃ d, (∀ i, v i ≠ d) ∧ overlap v g d := by
  classical
  obtain ⟨l,r,hl,hr,hleft,hright,hg⟩ := h
  have hw : ∃ i, l i ≠ 0 := by
    by_contra! h
    have hz := hl.2
    simp [h] at hz
  obtain ⟨i, hi⟩ := hw
  let s := (univ.image v).filter (fun x => x < c)
  have hne : s.Nonempty := ⟨v i,mem_filter.mpr
    ⟨mem_image.mpr ⟨i,mem_univ i,rfl⟩,hleft i hi⟩⟩
  let m := s.max' hne
  have hm : m < c := (mem_filter.mp (s.max'_mem hne)).2
  have he : ∃ d ∈ Set.Ioo m c, d ∉ Set.range v := by
    by_contra! h
    exact Set.Ioo_infinite hm ((Set.finite_range v).subset h)
  obtain ⟨d,hd,hn⟩ := he
  refine ⟨d,fun i h => hn ⟨i,h⟩,l,r,hl,hr,?_,?_,hg⟩
  · intro k hk
    have hmem : v k ∈ s := mem_filter.mpr
      ⟨mem_image.mpr ⟨k,mem_univ k,rfl⟩,hleft k hk⟩
    exact (s.le_max' _ hmem).trans_lt hd.1
  · intro k hk
    exact hd.2.trans (hright k hk)

theorem population_covariance_iff {v : I → ℝ} {g : I → J → ℝ} :
    (∀ c, ¬ overlap v g c) ↔
    ∀ p, Prior p → impure p v → ∃ j, covariance p v (fun i => g i j) ≠ 0 := by
  constructor
  · intro h p hp hi
    by_contra! hz
    exact h _ (stalled_has_overlap hp hi hz)
  · intro h c hc
    obtain ⟨p,hp,hi,_,hz⟩ := overlap_has_stall hc
    obtain ⟨j,hj⟩ := h p hp hi
    exact hj (hz j)

private theorem avg_add (p f g : I → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp [avg,mul_add,sum_add_distrib]

private theorem avg_sub (p f g : I → ℝ) :
    avg p (fun i => f i - g i) = avg p f - avg p g := by
  simp [avg,mul_sub,sum_sub_distrib]

private theorem avg_smul (p f : I → ℝ) (a : ℝ) :
    avg p (fun i => a * f i) = a * avg p f := by
  simp [avg,mul_left_comm,mul_sum]

private theorem avg_const {p : I → ℝ} (h : Prior p) (a : ℝ) :
    avg p (fun _ => a) = a := by
  rw [avg,← sum_mul,h.2,one_mul]

private theorem shifted_covariance {p v f : I → ℝ} (hp : Prior p) :
    avg p (fun i => (v i-avg p v)*(f i-avg p f)) = covariance p v f := by
  have he : (fun i => (v i-avg p v)*(f i-avg p f)) =
      (fun i => (v i-avg p v)*f i - (avg p f)*(v i-avg p v)) := by
    funext i; ring
  rw [he,avg_sub,avg_smul,center_sum hp,mul_zero,sub_zero]
  rfl

/-- The exact difference of population squared losses for any affine sensor
    predictor. For a binary sensor this parameterizes both child means. -/
theorem split_loss_identity {p v f : I → ℝ} (hp : Prior p) (a b : ℝ) :
    score p v f a b - var p v =
    (a+b*avg p f-avg p v)^2 + b^2*var p f - 2*b*covariance p v f := by
  let A := a+b*avg p f-avg p v
  have he (i) :
      (v i - (a+b*f i))^2 - (v i-avg p v)^2 =
        A^2 + b^2*(f i-avg p f)^2 - 2*b*((v i-avg p v)*(f i-avg p f)) +
        (2*A*b)*(f i-avg p f) - (2*A)*(v i-avg p v) := by
    dsimp [A]
    ring
  unfold score var
  rw [← avg_sub]
  rw [show (fun i => (v i - (a+b*f i))^2 - (v i-avg p v)^2) =
      (fun i => A^2 + b^2*(f i-avg p f)^2 - 2*b*((v i-avg p v)*(f i-avg p f)) +
        (2*A*b)*(f i-avg p f) - (2*A)*(v i-avg p v)) by
          funext i; exact he i]
  simp only [avg_sub,avg_add,avg_const hp,avg_smul,shifted_covariance hp,
    center_sum hp,mul_zero,add_zero,sub_zero]

private theorem var_nonneg {p f : I → ℝ} (hp : Prior p) : 0 ≤ var p f :=
  sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)

theorem impure_iff_positive_variance {p v : I → ℝ} (hp : Prior p) :
    impure p v ↔ 0 < var p v := by
  constructor
  · rintro ⟨i,hi,hn⟩
    exact sum_nonneg_of_pos (fun k => mul_nonneg (hp.1 k) (sq_nonneg _))
      ⟨i,mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))⟩
  · intro hv
    by_contra hz
    have he (i) : p i * (v i-avg p v)^2 = 0 := by
      by_cases h : 0 < p i
      · have hv' : v i = avg p v := by
          by_contra hh
          exact hz ⟨i,h,hh⟩
        rw [hv',sub_self]; simp
      · rw [le_antisymm (le_of_not_gt h) (hp.1 i),zero_mul]
    have hn : var p v = 0 := sum_eq_zero (fun i _ => he i)
    exact hv.ne' hn

/-- At nondegenerate sensors the gain Cov²/Var is attained and no other
    pair of child predictors gives a greater gain. -/
theorem optimal_split_gain {p v f : I → ℝ} (hp : Prior p) (hD : 0 < var p f) :
    ∃ a b, var p v - score p v f a b = (covariance p v f)^2 / var p f ∧
      ∀ a' b', score p v f a b ≤ score p v f a' b' := by
  let C := covariance p v f
  let D := var p f
  let b := C/D
  let a := avg p v-b*avg p f
  have hD' : D ≠ 0 := hD.ne'
  have ident (a' b' : ℝ) : score p v f a' b' - var p v =
      (a'+b'*avg p f-avg p v)^2 + D*(b'-b)^2 - C^2/D := by
    rw [split_loss_identity hp]
    change (a'+b'*avg p f-avg p v)^2 + b'^2*D - 2*b'*C = _
    dsimp [b]
    field_simp [hD']
    ring
  have ha : a+b*avg p f-avg p v = 0 := by dsimp [a]; ring
  have hh := ident a b
  rw [ha,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_sub] at hh
  refine ⟨a,b,?_ ,?_⟩
  · linarith
  · intro a' b'
    nlinarith [ident a' b', sq_nonneg (a'+b'*avg p f-avg p v),
      mul_nonneg hD.le (sq_nonneg (b'-b))]

private theorem cov_zero_of_var_zero {p v f : I → ℝ} (hp : Prior p) (h : var p f = 0) :
    covariance p v f = 0 := by
  have hz : ∀ i, p i * (f i-avg p f)^2 = 0 := by
    intro i
    exact (sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hp.1 k) (sq_nonneg _))).mp h i (mem_univ i)
  rw [← shifted_covariance hp]
  unfold avg
  apply sum_eq_zero
  intro i _
  rcases mul_eq_zero.mp (hz i) with h | h
  · rw [h,zero_mul]
  · change p i * ((v i-avg p v)*(f i-avg p f)) = 0
    rw [pow_eq_zero h,mul_zero,mul_zero]

/-- Exact strict improvement and (when variance is positive) the attaining
    gain. The forward implication also covers the degenerate constant sensor. -/
theorem improving_iff_covariance {p v f : I → ℝ} (hp : Prior p) :
    (∃ a b, score p v f a b < var p v) ↔ covariance p v f ≠ 0 := by
  constructor
  · rintro ⟨a,b,h⟩ hz
    have he := split_loss_identity (v:=v) (f:=f) hp a b
    rw [hz,mul_zero,sub_zero] at he
    nlinarith [sq_nonneg (a+b*avg p f-avg p v),
      mul_nonneg (sq_nonneg b) (var_nonneg (f:=f) hp)]
  · intro hz
    let C := covariance p v f
    let D := var p f
    have hD : 0 < D := lt_of_le_of_ne (var_nonneg hp) (Ne.symm fun h => hz (cov_zero_of_var_zero hp h))
    have hC : C ≠ 0 := hz
    let b := C/D
    let a := avg p v-b*avg p f
    refine ⟨a,b,?_⟩
    have he := split_loss_identity (v:=v) (f:=f) hp a b
    change score p v f a b - var p v = (a+b*avg p f-avg p v)^2+b^2*D-2*b*C at he
    have hh : (a+b*avg p f-avg p v)^2+b^2*D-2*b*C = -(C^2/D) := by
      dsimp [a,b]; field_simp [hD.ne']; ring
    rw [hh] at he
    linarith [div_pos (sq_pos_of_ne_zero hC) hD]

def BinarySplit (p v f : I → ℝ) : Prop :=
  ∃ left right, avg p (fun i => (v i-(if f i = 0 then left else right))^2) < var p v

theorem binary_improvement_iff {p v f : I → ℝ} (hp : Prior p)
    (hf : ∀ i, f i = 0 ∨ f i = 1) :
    BinarySplit p v f ↔ covariance p v f ≠ 0 := by
  rw [← improving_iff_covariance hp]
  constructor
  · rintro ⟨a,r,h⟩
    refine ⟨a,r-a,?_⟩
    unfold score
    have he (i) : a+(r-a)*f i = (if f i = 0 then a else r) := by
      rcases hf i with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [he]; exact h
  · rintro ⟨a,b,h⟩
    refine ⟨a,a+b,?_⟩
    have he (i) : (if f i = 0 then a else a+b) = a+b*f i := by
      rcases hf i with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [he]
    exact h

theorem population_binary_split_iff {v : I → ℝ} {g : I → J → ℝ}
    (hg : ∀ i j, g i j = 0 ∨ g i j = 1) :
    (∀ c, ¬ overlap v g c) ↔
    ∀ p, Prior p → impure p v → ∃ j, BinarySplit p v (fun i => g i j) := by
  rw [population_covariance_iff]
  exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun _ =>
    exists_congr fun j => (binary_improvement_iff hp (fun i => hg i j)).symm

/-- Source-facing form: a cut may be taken strictly between response levels,
    and variance is the impurity statistic. -/
theorem gap_binary_split_iff {v : I → ℝ} {g : I → J → ℝ}
    (hg : ∀ i j, g i j = 0 ∨ g i j = 1) :
    (∀ c, (∀ i, v i ≠ c) → ¬ overlap v g c) ↔
    ∀ p, Prior p → 0 < var p v → ∃ j, BinarySplit p v (fun i => g i j) := by
  constructor
  · intro h p hp hv
    apply (population_binary_split_iff hg).mp _ p hp ((impure_iff_positive_variance hp).mpr hv)
    intro c hc
    obtain ⟨d,hd,he⟩ := overlap_moves_to_gap hc
    exact h d hd he
  · intro h c _ hc
    apply (population_binary_split_iff hg).mpr _ c hc
    intro p hp hi
    exact h p hp ((impure_iff_positive_variance hp).mp hi)

end GSD23.SensorSplit
