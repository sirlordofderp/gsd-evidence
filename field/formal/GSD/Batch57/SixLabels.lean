import AtlasB31HiddenCycle
import Mathlib.Tactic

namespace Review.Six
open GSD31.HiddenCycle
noncomputable section

def gen (d : ℝ) (f : Bool → Site → ℝ) (b : Bool) (i : Site) :=
  f (!b) i - f b i + if b then generator (2-d) d (f b) i else generator 1 1 (f b) i

theorem uniform (d : ℝ) (f : Bool → Site → ℝ) :
    (sum3 (gen d f false) + sum3 (gen d f true)) / 6 = 0 := by
  simp [sum3,gen,generator,jump]
  ring

theorem visible (d : ℝ) (f : Bool → ℝ) (b : Bool) (i : Site) :
    gen d (fun a _ => f a) b i = f (!b) - f b := by
  cases b <;> simp [gen,generator,sum3]

theorem activity (d : ℝ) (b : Bool) (i : Site) :
    1 + sum3 (if b then jump (2-d) d i else jump 1 1 i) = 3 := by
  cases b <;> cases i <;> simp [jump,sum3] <;> ring

def sigma (d : ℝ) := (edgeLogSum 1 1 + edgeLogSum (2-d) d) / 2
def rate (d : ℝ) := (1-d)*Real.log ((2-d)/d)
theorem formula (d : ℝ) (hd : 0 < d) (h : d ≤ 1) : sigma d = rate d := by
  unfold sigma rate
  rw [imbalance 1 1 (by norm_num) (by norm_num), imbalance (2-d) d (by linarith) hd]
  ring

theorem attain (s : ℝ) (hs : 0 ≤ s) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ sigma d = s := by
  let t := 2*s+2
  let d := (Real.exp t)⁻¹
  have hd : 0 < d := by dsimp only [d]; positivity
  have h2 : 2 ≤ Real.exp t := by
    have := Real.add_one_le_exp t
    dsimp only [t] at *
    linarith
  have hu : d ≤ 1/2 := by
    dsimp only [d]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hlog : t ≤ Real.log ((2-d)/d) := by
    have hx : Real.exp t ≤ (2-d)/d := by
      rw [le_div_iff hd]
      have e : Real.exp t * d = 1 := mul_inv_cancel (Real.exp_pos _).ne'
      linarith
    exact (Real.log_exp t) ▸ Real.log_le_log (Real.exp_pos t) hx
  have high : s ≤ rate d := by
    unfold rate
    have := mul_le_mul (show (1:ℝ)/2 ≤ 1-d by linarith) hlog
      (show 0 ≤ t by dsimp only [t]; linarith) (by linarith)
    dsimp only [t] at *
    linarith
  have hc : ContinuousOn rate (Set.Icc d 1) := by
    unfold rate
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.log
    · exact ContinuousOn.div (by fun_prop) continuousOn_id (fun x hx => (hd.trans_le hx.1).ne')
    · intro x hx
      exact (div_pos (by linarith [hx.2]) (hd.trans_le hx.1)).ne'
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' (show d ≤ 1 by linarith) hc
    (show s ∈ Set.Icc (rate 1) (rate d) from ⟨by simpa [rate] using hs,high⟩)
  exact ⟨x,hd.trans_le hx.1,hx.2,(formula x (hd.trans_le hx.1) hx.2).trans h⟩

#print axioms uniform
#print axioms visible
#print axioms activity
#print axioms formula
#print axioms attain
end
end Review.Six
