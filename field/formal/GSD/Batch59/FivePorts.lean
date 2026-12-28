import Mathlib.Tactic
namespace Review.Ports
noncomputable section

def horn (a b c d e : ℝ) :=
  (a+b+c+d+e)^2 - 4*(a*b+b*c+c*d+d*e+e*a)

theorem path (a b c d m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hm : 0 ≤ m) :
    0 ≤ horn (a+m) (b+m) (c+m) (d+m) m := by
  unfold horn
  have z : 0 ≤ (a+c-b-d)^2 + 4*a*d + 2*m*(a+b+c+d) + 5*m^2 := by positivity
  linarith only [z]

theorem copositive (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ horn a b c d e := by
  let s : Finset ℝ := {a,b,c,d,e}
  obtain ⟨m, hm, le⟩ := Finset.exists_min_image s id ⟨a, by simp [s]⟩
  have la : m ≤ a := le a (by simp [s])
  have lb : m ≤ b := le b (by simp [s])
  have lc : m ≤ c := le c (by simp [s])
  have ld : m ≤ d := le d (by simp [s])
  have le' : m ≤ e := le e (by simp [s])
  simp only [s, Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · have z := path (b-m) (c-m) (d-m) (e-m) m (by linarith) (by linarith) (by linarith) (by linarith) ha
    unfold horn at *
    linarith only [z]
  · have z := path (c-m) (d-m) (e-m) (a-m) m (by linarith) (by linarith) (by linarith) (by linarith) hb
    unfold horn at *
    linarith only [z]
  · have z := path (d-m) (e-m) (a-m) (b-m) m (by linarith) (by linarith) (by linarith) (by linarith) hc
    unfold horn at *
    linarith only [z]
  · have z := path (e-m) (a-m) (b-m) (c-m) m (by linarith) (by linarith) (by linarith) (by linarith) hd
    unfold horn at *
    linarith only [z]
  · have z := path (a-m) (b-m) (c-m) (d-m) m (by linarith) (by linarith) (by linarith) (by linarith) he
    unfold horn at *
    linarith only [z]

theorem repair_lower (N ε : ℝ) (cap : 0 ≤ 5 - 5*Real.sqrt 5/2 + N*ε) :
    20*((Real.sqrt 5 - 2)/8) ≤ N*ε := by linarith

theorem cyclic (a c b : ℝ) (h : a+c=1) (h' : (1+2*b)*(a*c)=2*b) :
    (1/2+b)*(a^2+1+c^2)=1 ∧ (1/2+b)*(a+c)=1/2+b ∧ (1/2+b)*(a*c)=b := by
  refine ⟨?_, by rw [h,mul_one], by linarith⟩
  have t : (1+2*b)*(a+c)^2 = 1+2*b := by rw [h]; ring
  linarith

theorem star_error (x y : ℝ) :
    |5*((2/25*x-1/25)-(2/25*y-1/25))| = 2/5*|x-y| := by
  rw [show 5*((2/25*x-1/25)-(2/25*y-1/25)) = 2/5*(x-y) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/5)]

#print axioms path
#print axioms copositive
#print axioms repair_lower
#print axioms cyclic
#print axioms star_error
end
end Review.Ports
