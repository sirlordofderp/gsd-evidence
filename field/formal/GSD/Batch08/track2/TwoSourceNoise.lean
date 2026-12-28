import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace GSD08.TwoSourceNoise
/-- A single pair of observed readings licensed in both possible worlds:
one with zero shift at baseline y, one with shift d at baseline x. -/
def Alias (W d ε : ℝ) : Prop :=
  ∃ x y u v : ℝ, 0 ≤ x ∧ x ≤ W ∧ 0 ≤ y ∧ y ≤ W ∧
    |u-x| ≤ ε ∧ |u-y| ≤ ε ∧ |v-(x+d)| ≤ ε ∧ |v-y| ≤ ε

theorem alias_iff (W d ε : ℝ) (hw : 0 ≤ W) (hd : 0 ≤ d) (he : 0 ≤ ε) :
    Alias W d ε ↔ d ≤ 2*ε + min W (2*ε) := by
  constructor
  · rintro ⟨x,y,u,v,hx,_,_,hy,ux,uy,vx,vy⟩
    rw [abs_le] at ux uy vx vy
    have hA : y-x ≤ W := by linarith
    have hB : y-x ≤ 2*ε := by linarith
    have hm := le_min hA hB
    linarith
  · intro bound
    let m := min W (2*ε)
    let r := min d m
    have pm : 0 ≤ m := le_min hw (by linarith)
    have pr : 0 ≤ r := le_min hd pm
    have rd : r ≤ d := min_le_left .. 
    have rm : r ≤ m := min_le_right ..
    have re : r ≤ 2*ε := rm.trans (min_le_right ..)
    have rw' : r ≤ W := rm.trans (min_le_left ..)
    have gap : d - r ≤ 2*ε := by
      rcases le_total d m with h|h
      · simp only [r,min_eq_left h,sub_self]; linarith
      · simp only [r,min_eq_right h]
        change d ≤ 2*ε + m at bound
        linarith
    refine ⟨0,r,r/2,(r+d)/2,le_rfl,hw,pr,rw',?_,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- In particular the boundary is an alias (closed error bars). -/
theorem separation_iff (W d ε : ℝ) (hw : 0 ≤ W) (hd : 0 ≤ d) (he : 0 ≤ ε) :
    ¬ Alias W d ε ↔ 2*ε + min W (2*ε) < d := by
  rw [alias_iff W d ε hw hd he, not_le]
end GSD08.TwoSourceNoise
