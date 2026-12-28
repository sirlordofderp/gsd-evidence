import Mathlib.Tactic

namespace GSD11.ThermalDrive

def geo (c : ℝ) : ℕ → ℝ
 | 0 => 0
 | n+1 => 1+c*geo c n

noncomputable def posSum : List ℝ → ℝ
 | [] => 0
 | a::t => max a 0 + posSum t

def mass (c w : ℝ) : List ℝ → ℝ
 | [] => 0
 | a::t => (c*w+a) + mass c (c*w+a) t

theorem geo_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 0 ≤ geo c n := by
  induction n with
  | zero => simp [geo]
  | succ n ih => simp only [geo]; positivity

theorem geo_step {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : geo c n ≤ geo c (n+1) := by
  induction n with
  | zero => simp [geo]
  | succ n ih => exact add_le_add_left (mul_le_mul_of_nonneg_left ih hc) 1

theorem pos_nonneg (l : List ℝ) : 0 ≤ posSum l := by
  induction l with
  | nil => exact le_refl _
  | cons a t ih => exact add_nonneg (le_max_right _ _) ih

theorem mass_bound {c : ℝ} (hc : 0 ≤ c) (l : List ℝ) (w : ℝ) :
    mass c w l ≤ c*geo c l.length*w + geo c l.length*posSum l := by
  induction l generalizing w with
  | nil => simp [mass,geo,posSum]
  | cons a t ih =>
    have ha := mul_le_mul_of_nonneg_left (le_max_left a 0) (geo_nonneg hc (t.length+1))
    have ht := mul_le_mul_of_nonneg_right (geo_step hc t.length) (pos_nonneg t)
    simp only [List.length_cons,mass,posSum,geo] at ha ht ⊢
    calc
      _ ≤ _ := add_le_add_left (ih (c*w+a)) (c*w+a)
      _ = c*(1+c*geo c t.length)*w + (1+c*geo c t.length)*a + geo c t.length*posSum t := by ring
      _ ≤ _ := by linarith [ha,ht]

theorem normalized_floor {c : ℝ} (hc : 0 ≤ c) (l : List ℝ) (h : mass c 0 l = 1) :
    1 ≤ geo c l.length * posSum l := by simpa [h] using mass_bound hc l 0

end GSD11.ThermalDrive
