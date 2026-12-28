import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace GSD27.DigitalCharts
noncomputable section

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def normSq (a : Vec) : ℝ := a.x^2+a.y^2+a.z^2
def distSq (a b : Vec) : ℝ := (a.x-b.x)^2+(a.y-b.y)^2+(a.z-b.z)^2
def dot (a b : Vec) : ℝ := a.x*b.x+a.y*b.y+a.z*b.z

/-- Coordinates after moving the chosen pivot to the first slot and setting its sign positive. -/
def chartRaw (u v : ℝ) : Vec := ⟨1,u,v⟩
def radius (u v : ℝ) : ℝ := Real.sqrt (1+u^2+v^2)
def normalized (u v : ℝ) : Vec :=
  ⟨1/radius u v, u/radius u v, v/radius u v⟩

theorem radius_sq (u v : ℝ) : (radius u v)^2 = 1+u^2+v^2 := by
  apply Real.sq_sqrt
  nlinarith [sq_nonneg u,sq_nonneg v]

theorem radius_ge_one (u v : ℝ) : 1 ≤ radius u v := by
  have h := radius_sq u v
  have h0 : 0 ≤ radius u v := Real.sqrt_nonneg _
  nlinarith [sq_nonneg u, sq_nonneg v]

theorem normalized_unit (u v : ℝ) : normSq (normalized u v) = 1 := by
  have h : radius u v ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (radius_ge_one u v))
  simp only [normSq,normalized,div_pow,one_pow]
  rw [← add_div, ← add_div, ← radius_sq, div_self (pow_ne_zero _ h)]

theorem squarefree_readout (u v : ℝ) (q : Vec) :
    (dot q (normalized u v))^2 = (dot q (chartRaw u v))^2/(1+u^2+v^2) := by
  simp only [dot,normalized,chartRaw,mul_one,← mul_div_assoc,← add_div,div_pow,radius_sq]

/-- A normalized chart cannot increase Euclidean distance in the two input ratios. -/
theorem chart_contraction (u v w z : ℝ) :
    distSq (normalized u v) (normalized w z) ≤ (u-w)^2+(v-z)^2 := by
  let a := normalized u v
  let b := normalized w z
  let r := radius u v
  let s := radius w z
  have ha : normSq a = 1 := normalized_unit _ _
  have hb : normSq b = 1 := normalized_unit _ _
  have hr : 1 ≤ r := radius_ge_one _ _
  have hs : 1 ≤ s := radius_ge_one _ _
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hs)
  have hax : r*a.x=1 := by change r*(1/r)=1; field_simp
  have hay : r*a.y=u := by change r*(u/r)=u; field_simp
  have haz : r*a.z=v := by change r*(v/r)=v; field_simp
  have hbx : s*b.x=1 := by change s*(1/s)=1; field_simp
  have hby : s*b.y=w := by change s*(w/s)=w; field_simp
  have hbz : s*b.z=z := by change s*(z/s)=z; field_simp
  have hid : (r*a.x-s*b.x)^2+(r*a.y-s*b.y)^2+(r*a.z-s*b.z)^2 =
      r*s*distSq a b + (r-s)^2 := by
    unfold normSq at ha hb
    unfold distSq
    linear_combination (r^2-r*s)*ha + (s^2-r*s)*hb
  rw [hax,hay,haz,hbx,hby,hbz] at hid
  have hd : 0 ≤ distSq a b := by unfold distSq; positivity
  have hrs : 1 ≤ r*s := by nlinarith only [hr,hs,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]
  change distSq a b ≤ _
  nlinarith only [hid,sq_nonneg (r-s),mul_nonneg (sub_nonneg.mpr hrs) hd]

theorem rounded_coordinate_error {u v w z δ : ℝ}
    (hu : (u-w)^2 ≤ δ^2) (hv : (v-z)^2 ≤ δ^2) :
    distSq (normalized u v) (normalized w z) ≤ 2*δ^2 := by
  linarith [chart_contraction u v w z]

private theorem dot_sq_le (q a : Vec) : (dot q a)^2 ≤ normSq q * normSq a := by
  have id : normSq q * normSq a - (dot q a)^2 =
      (q.x*a.y-q.y*a.x)^2+(q.x*a.z-q.z*a.x)^2+(q.y*a.z-q.z*a.y)^2 := by
    unfold dot normSq
    ring
  apply sub_nonneg.mp
  rw [id]
  positivity

/-- The rank-one intensity error at any unit direction is at most twice
the Euclidean direction error, here written without square roots. -/
theorem intensity_error (q a b : Vec) (hq : normSq q = 1) (ha : normSq a = 1)
    (hb : normSq b = 1) : ((dot q a)^2 - (dot q b)^2)^2 ≤ 4*distSq a b := by
  let d : Vec := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
  have hd : normSq d = distSq a b := rfl
  have hdq : dot q d = dot q a - dot q b := by simp [d,dot]; ring
  have hδ := dot_sq_le q d
  rw [hq,one_mul,hd,hdq] at hδ
  have hqa := dot_sq_le q a
  have hqb := dot_sq_le q b
  rw [hq,ha,one_mul] at hqa
  rw [hq,hb,one_mul] at hqb
  have hp : (dot q a+dot q b)^2 ≤ 4 := by
    nlinarith [sq_nonneg (dot q a-dot q b)]
  calc
    _ = (dot q a-dot q b)^2*(dot q a+dot q b)^2 := by ring
    _ ≤ (dot q a-dot q b)^2*4 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ ≤ 4*distSq a b := by linarith

theorem rounded_query_error {u v w z δ : ℝ} (q : Vec) (hq : normSq q = 1)
    (hu : (u-w)^2 ≤ δ^2) (hv : (v-z)^2 ≤ δ^2) :
    ((dot q (normalized u v))^2 - (dot q (normalized w z))^2)^2 ≤ 8*δ^2 := by
  linarith [intensity_error q (normalized u v) (normalized w z) hq
    (normalized_unit _ _) (normalized_unit _ _), rounded_coordinate_error hu hv]

/-- Possible fixed-format records: a pivot choice and two bounded grid indices. -/
abbrev Label (n : ℕ) : Type := Fin 3 × Fin (2*n+1) × Fin (2*n+1)

theorem label_count (n : ℕ) : Fintype.card (Label n) = 3*(2*n+1)^2 := by
  simp [Label, Fintype.card_prod,pow_two]

end
end GSD27.DigitalCharts
