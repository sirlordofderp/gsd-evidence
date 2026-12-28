import Mathlib.Tactic

namespace GSD07.Triangle
structure Tri where
  x : ℝ
  y : ℝ
  z : ℝ
def feasible (w : Tri) := w.x+w.y+w.z=0 ∧ (-1≤w.x ∧ w.x≤3) ∧
  (-1≤w.y ∧ w.y≤3) ∧ (-1≤w.z ∧ w.z≤3)
def bounds (p : Tri) (r : ℝ) := ∀ w, feasible w →
  |p.x-w.x|≤r ∧ |p.y-w.y|≤r ∧ |p.z-w.z|≤r

theorem unrestricted (r : ℝ) : (∃ p, bounds p r) ↔ 3/2 ≤ r := by
  constructor
  · rintro ⟨p,h⟩
    have a := (abs_le.mp (h ⟨2,-1,-1⟩ (by norm_num [feasible])).1).1
    have b := (abs_le.mp (h ⟨-1,2,-1⟩ (by norm_num [feasible])).1).2
    dsimp at a b; linarith
  · intro hr
    refine ⟨⟨1/2,1/2,1/2⟩,?_⟩
    rintro ⟨x,y,z⟩ ⟨hz,hx,hy,hw⟩
    dsimp at *; simp only [abs_le]; exact ⟨⟨by linarith [hx.1,hy.1,hw.1], by linarith [hx.1]⟩, ⟨by linarith [hx.1,hy.1,hw.1], by linarith [hy.1]⟩, ⟨by linarith [hx.1,hy.1,hw.1], by linarith [hw.1]⟩⟩

theorem coherent (r : ℝ) : (∃ p, p.x+p.y+p.z=0 ∧ bounds p r) ↔ 2 ≤ r := by
  constructor
  · rintro ⟨p,hp,h⟩
    have a := (abs_le.mp (h ⟨2,-1,-1⟩ (by norm_num [feasible])).1).1
    have b := (abs_le.mp (h ⟨-1,2,-1⟩ (by norm_num [feasible])).2.1).1
    have c := (abs_le.mp (h ⟨-1,-1,2⟩ (by norm_num [feasible])).2.2).1
    dsimp at a b c; linarith
  · intro hr
    refine ⟨⟨0,0,0⟩,by norm_num,?_⟩
    rintro ⟨x,y,z⟩ ⟨hz,hx,hy,hw⟩
    dsimp at *; simp only [abs_le]; exact ⟨⟨by linarith [hx.1,hy.1,hw.1], by linarith [hx.1]⟩, ⟨by linarith [hx.1,hy.1,hw.1], by linarith [hy.1]⟩, ⟨by linarith [hx.1,hy.1,hw.1], by linarith [hw.1]⟩⟩
end GSD07.Triangle
