import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic

/-! BRG-056 under an explicit finite-time flux model.
The integrated lower bound uses the supporting line for the two opposing
fluxes, rather than assuming weighted Jensen as another premise.
The transfer is the integral of signed current; work is a separate premise. -/
namespace GSD34.BinaryWrite
open MeasureTheory Set intervalIntegral

/-- Real inverse hyperbolic tangent on the open interval (-1,1). -/
noncomputable def atanh (x : ℝ) : ℝ := Real.log ((1+x)/(1-x))/2
noncomputable def entropy (a b : ℝ) : ℝ := (a-b)*Real.log (a/b)
noncomputable def bound (κ τ z : ℝ) : ℝ := 2*z*atanh (z/(κ*τ))

theorem signed_ratio_in_domain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b)/(a+b) ∈ Ioo (-1:ℝ) 1 := by
  exact ⟨(lt_div_iff (add_pos ha hb)).2 (by linarith),
    (div_lt_iff (add_pos ha hb)).2 (by linarith)⟩

private theorem affinity_scale {B z : ℝ} (hB : 0 < B) (hZ : z < B) :
    (1+z/B)/(1-z/B) = (B+z)/(B-z) := by
  have hd : 1-z/B ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_iff hB).2 (by simpa using hZ)))
  field_simp [hB.ne', (sub_pos.mpr hZ).ne', hd]


theorem activity_entropy_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    entropy a b = (a+b)*(2*((a-b)/(a+b))*atanh ((a-b)/(a+b))) := by
  have eq : (a+b+(a-b))/(a+b-(a-b)) = a/b := by
    rw [show a+b+(a-b) = 2*a by ring,show a+b-(a-b) = 2*b by ring]
    field_simp [hb.ne']; ring
  rw [atanh, affinity_scale (add_pos ha hb) (by linarith), eq]
  unfold entropy
  field_simp [(add_pos ha hb).ne']
  ring

private theorem scaled_log_lower {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    a*Real.log r + a - r*b ≤ a*Real.log (a/b) := by
  have hp := mul_pos hr hb
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp ha)) ha.le
  rw [Real.log_div hp.ne' ha.ne', Real.log_mul hr.ne' hb.ne'] at h
  have e : a * (r*b/a-1) = r*b-a := by field_simp [ha.ne']
  rw [e] at h
  rw [Real.log_div ha.ne' hb.ne']
  linarith

/-- A simultaneous supporting lower bound for forward and reverse flux. -/
theorem reference_support {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    (Real.log r + (r-1/r)/2)*(a-b) + (1-(r+1/r)/2)*(a+b) ≤ entropy a b := by
  have f := scaled_log_lower ha hb hr
  have g := scaled_log_lower hb ha (one_div_pos.mpr hr)
  rw [Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub] at g
  have e : (Real.log r + (r-1/r)/2)*(a-b) + (1-(r+1/r)/2)*(a+b)
         = (a*Real.log r + a - r*b) + (b*(-Real.log r) + b - (1/r)*a) := by ring
  rw [e]
  have h := add_le_add f g
  rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne'] at h
  unfold entropy
  rw [Real.log_div ha.ne' hb.ne']
  linarith

private theorem cap_coefficient_nonpositive {r : ℝ} (hr : 0 < r) :
    1-(r+1/r)/2 ≤ 0 := by
  have h : 0 ≤ (r-1)^2/r := div_nonneg (sq_nonneg _) hr.le
  rw [show (r-1)^2/r = r+1/r-2 by field_simp [hr.ne']; ring] at h
  linarith

private theorem scaled_log_strict {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hne : a ≠ r*b) :
    a*Real.log r + a - r*b < a*Real.log (a/b) := by
  have hp := mul_pos hr hb
  have hneq : r*b/a ≠ 1 := fun e => hne (by
    have E := (div_eq_iff ha.ne').1 e
    linarith)
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hp ha) hneq) ha
  rw [Real.log_div hp.ne' ha.ne', Real.log_mul hr.ne' hb.ne'] at h
  have e : a * (r*b/a-1) = r*b-a := by field_simp [ha.ne']
  rw [e] at h
  rw [Real.log_div ha.ne' hb.ne']
  linarith

private theorem support_eq_forces_ratio {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (he : (Real.log r + (r-1/r)/2)*(a-b) + (1-(r+1/r)/2)*(a+b) = entropy a b) :
    a=r*b := by
  by_contra hn
  have f := scaled_log_strict ha hb hr hn
  have g := scaled_log_lower hb ha (one_div_pos.mpr hr)
  rw [Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub] at g
  have e : (Real.log r + (r-1/r)/2)*(a-b) + (1-(r+1/r)/2)*(a+b)
         = (a*Real.log r + a - r*b) + (b*(-Real.log r) + b - (1/r)*a) := by ring
  rw [e,entropy,Real.log_div ha.ne' hb.ne'] at he
  have h := add_lt_add_of_lt_of_le f g
  rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne'] at h
  linarith

private theorem cap_coefficient_negative {r : ℝ} (hr : 1 < r) :
    1-(r+1/r)/2 < 0 := by
  have hr0 : 0 < r := by linarith
  have h : 0 < (r-1)^2/r := div_pos (pow_pos (sub_pos.mpr hr) _) hr0
  rw [show (r-1)^2/r = r+1/r-2 by field_simp [hr0.ne']; ring] at h
  linarith

private theorem cap_cancel {B z : ℝ} (hZ : z < B) (hP : 0 < B+z) :
    let r := (B+z)/(B-z)
    ((r-1/r)/2)*z + (1-(r+1/r)/2)*B = 0 := by
  dsimp
  field_simp [(sub_pos.mpr hZ).ne',hP.ne']
  ring

/-- The entropy per unit activity is convex on the whole signed domain. -/
theorem normalized_entropy_convex :
    ConvexOn ℝ (Ioo (-1:ℝ) 1) (fun x => 2*x*atanh x) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy α β hα hβ hsum
  simp only [smul_eq_mul]
  let c := α*x+β*y
  have hc : c ∈ Ioo (-1:ℝ) 1 := (convex_Ioo (-1:ℝ) 1) hx hy hα hβ hsum
  let r := (1+c)/(1-c)
  let m := Real.log r+(r-1/r)/2
  let k := 1-(r+1/r)/2
  have hcp : 0 < 1+c := by linarith [hc.1]
  have hr : 0 < r := div_pos hcp (sub_pos.mpr hc.2)
  have supp : ∀ x ∈ Ioo (-1:ℝ) 1, m*x+k ≤ 2*x*atanh x := by
    intro u hu
    let a := (1+u)/2
    let b := (1-u)/2
    have ha : 0 < a := by dsimp [a]; linarith [hu.1]
    have hb : 0 < b := by dsimp [b]; linarith [hu.2]
    have hs : a+b=1 := by dsimp [a,b]; ring
    have hd : a-b=u := by dsimp [a,b]; ring
    have h := reference_support ha hb hr
    have e := activity_entropy_identity ha hb
    rw [hs,hd,div_one,one_mul] at e
    rw [e,hs,hd,mul_one] at h
    exact h
  have he : m*c+k=2*c*atanh c := by
    have t := cap_cancel hc.2 hcp
    change ((r-1/r)/2)*c+k*1=0 at t
    change (Real.log r+(r-1/r)/2)*c+k=2*c*(Real.log r/2)
    linear_combination t
  change 2*c*atanh c ≤ _
  rw [← he]
  calc
    m*c+k = α*(m*x+k)+β*(m*y+k) := by
      dsimp [c]
      linear_combination -k*hsum
    _ ≤ α*(2*x*atanh x)+β*(2*y*atanh y) :=
      add_le_add (mul_le_mul_of_nonneg_left (supp x hx) hα) (mul_le_mul_of_nonneg_left (supp y hy) hβ)

/-- Lebesgue integration over an actual positive length real time interval,
not a sequence of equal or discretely sampled flux bins. Positive a,b and
a+b≤κ are required on the closed interval. Integrability is explicit. -/
theorem integrated_entropy_bound {a b : ℝ → ℝ} {κ τ z : ℝ}
    (ht : 0 < τ) (hz : 0 < z) (hcap : z < κ*τ)
    (ha : ∀ t ∈ Icc 0 τ, 0 < a t) (hb : ∀ t ∈ Icc 0 τ, 0 < b t)
    (hk : ∀ t ∈ Icc 0 τ, a t + b t ≤ κ)
    (haI : IntervalIntegrable a volume 0 τ) (hbI : IntervalIntegrable b volume 0 τ)
    (hEI : IntervalIntegrable (fun t => entropy (a t) (b t)) volume 0 τ)
    (hNet : (∫ t in (0:ℝ)..τ, (a t-b t)) = z) :
    (bound κ τ z ≤ ∫ t in (0:ℝ)..τ, entropy (a t) (b t)) ∧
    ((∫ t in (0:ℝ)..τ, entropy (a t) (b t)) = bound κ τ z →
      ∀ᵐ t ∂(volume.restrict (Ioc 0 τ)), a t+b t=κ ∧ (a t-b t)/(a t+b t)=z/(κ*τ)) := by
  let J := fun t => a t-b t
  let B := κ*τ
  have hB : 0 < B := lt_trans hz hcap
  let r := (B+z)/(B-z)
  have hr : 0 < r := div_pos (add_pos hB hz) (sub_pos.mpr hcap)
  let L := Real.log r
  let M := (r-1/r)/2
  let C := 1-(r+1/r)/2
  have hJ : IntervalIntegrable J volume 0 τ := haI.sub hbI
  have hF : IntervalIntegrable (fun t => (L+M)*J t + C*κ) volume 0 τ :=
    (hJ.const_mul (L+M)).add intervalIntegrable_const
  let F := fun t => (L+M)*J t + C*κ
  let G := fun t => entropy (a t) (b t)
  have pointwise : ∀ t ∈ Icc 0 τ, F t ≤ G t := by
    intro t hh
    have hl := mul_le_mul_of_nonpos_left (hk t hh) (cap_coefficient_nonpositive hr)
    have h1 : (L+M)*J t+C*κ ≤ (L+M)*J t+C*(a t+b t) := add_le_add_left hl _
    exact h1.trans (reference_support (ha t hh) (hb t hh) hr)
  have hInt : (∫ t in (0:ℝ)..τ, F t) = bound κ τ z := by
    change (∫ t in (0:ℝ)..τ, ((L+M)*J t+C*κ)) = _
    rw [intervalIntegral.integral_add (hJ.const_mul (L+M)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    change (∫ t in (0:ℝ)..τ, J t) = z at hNet
    rw [hNet,sub_zero,smul_eq_mul]
    have hCan : M*z+C*B=0 := cap_cancel hcap (add_pos hB hz)
    change M*z+C*(κ*τ)=0 at hCan
    unfold bound atanh
    rw [affinity_scale hB hcap]
    change (L+M)*z+τ*(C*κ)=2*z*(L/2)
    linear_combination hCan
  constructor
  · rw [← hInt]
    exact intervalIntegral.integral_mono_on ht.le hF hEI pointwise
  · intro hEq
    have hμ : ∀ᵐ t ∂(volume.restrict (Ioc 0 τ)), t ∈ Ioc 0 τ :=
      ae_restrict_mem measurableSet_Ioc
    have hμle : F ≤ᵐ[volume.restrict (Ioc 0 τ)] G := by
      filter_upwards [hμ] with t h
      exact pointwise t (Ioc_subset_Icc_self h)
    have heq : F =ᵐ[volume.restrict (Ioc 0 τ)] G := by
      apply (MeasureTheory.integral_eq_iff_of_ae_le hF.1 hEI.1 hμle).1
      rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le]
      exact hInt.trans hEq.symm
    have hr1 : 1 < r := by
      change 1 < (B+z)/(B-z)
      apply (lt_div_iff (show 0 < B-z from sub_pos.mpr hcap)).2
      linarith only [hz]
    have hC : C < 0 := cap_coefficient_negative hr1
    filter_upwards [hμ,heq] with t hh he
    have H := Ioc_subset_Icc_self hh
    have hp := reference_support (ha t H) (hb t H) hr
    have hmid : (L+M)*J t+C*(a t+b t) ≤ G t := hp
    have hs : a t+b t=κ := by
      apply le_antisymm (hk t H)
      by_contra! hn
      have hstrict := mul_lt_mul_of_neg_left hn hC
      change (L+M)*J t+C*κ=G t at he
      linarith
    refine ⟨hs,?_⟩
    have hpEq : (L+M)*J t+C*(a t+b t)=G t := by rw [hs]; exact he
    have ratio := support_eq_forces_ratio (ha t H) (hb t H) hr hpEq
    have hsum := add_pos (ha t H) (hb t H)
    apply (div_eq_div_iff hsum.ne' hB.ne').2
    have ratio' : a t*(B-z)=(B+z)*b t := by
      exact (eq_div_iff (sub_pos.mpr hcap).ne').1 (by
        have rr : r*b t=(B+z)*b t/(B-z) := by dsimp [r]; ring
        exact ratio.trans rr)
    change (a t-b t)*B=z*(a t+b t)
    linarith

/-- The constant positive fluxes provide a mathematical sharpness witness.
No assertion about ability to realize these rates with an actual controller. -/
theorem constant_flux_attains {κ τ z : ℝ} (ht : 0 < τ) (hz : 0 < z)
    (hcap : z < κ*τ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=κ ∧ τ*(a-b)=z ∧
      (∫ _ in (0:ℝ)..τ, entropy a b) = bound κ τ z := by
  have hd : z/τ < κ := (div_lt_iff ht).2 hcap
  have hκ : 0 < κ := lt_trans (div_pos hz ht) hd
  let a := (κ+z/τ)/2
  let b := (κ-z/τ)/2
  have ha : 0 < a := by dsimp [a]; linarith [div_pos hz ht]
  have hb : 0 < b := by dsimp [b]; linarith
  have hsum : a+b=κ := by dsimp [a,b]; ring
  have hdiff : a-b=z/τ := by dsimp [a,b]; ring
  refine ⟨a,b,ha,hb,hsum,?_,?_⟩
  · rw [hdiff]; field_simp [ht.ne']
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul, activity_entropy_identity ha hb,
      hsum,hdiff, bound]
    have lhs : z/τ/κ = z/(κ*τ) := by rw [div_div,mul_comm τ κ]
    rw [lhs]
    field_simp [ht.ne',hκ.ne']
    ring

/-- Register-only single-bath bookkeeping. The first law fixes the sign
of heat Qout to the bath. DeltaS is dimensionless system entropy change;
Qout/kBT is dimensionless bath entropy change in the supplied balance. -/
theorem work_balance_from_ledger {W ΔU Qout ΔS ΔF kBT Sigma : ℝ} (hT : 0 < kBT)
    (hFirst : W=ΔU+Qout) (hFree : ΔF=ΔU-kBT*ΔS)
    (hEntropy : Sigma=ΔS+Qout/kBT) :
    W=ΔF+kBT*Sigma := by
  rw [hFirst,hFree,hEntropy]
  field_simp [hT.ne']
  ring

/-- Supplying the first/second-law work identity transfers the inequality,
at nonnegative kBT. This lemma does not assume that the identity is universal. -/
theorem work_bound_of_balance {κ τ z W ΔF kBT Sigma : ℝ} (hT : 0 ≤ kBT)
    (hWork : W = ΔF + kBT*Sigma) (hEntropy : bound κ τ z ≤ Sigma) :
    ΔF + kBT*bound κ τ z ≤ W := by
  rw [hWork]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hEntropy hT) _

end GSD34.BinaryWrite
