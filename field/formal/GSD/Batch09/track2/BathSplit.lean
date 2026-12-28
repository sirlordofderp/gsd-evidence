import Mathlib.Tactic

namespace GSD09.BathSplit

noncomputable def upRate (s : ℝ) := (1/4)*s + (1/2)*(1-2*s) + (3/4)*s
noncomputable def downRate (s : ℝ) := s + (1-2*s) + s
noncomputable def current (r x : ℝ) := x*(r-1/2)/(1+1/2)

theorem same_boundary (s : ℝ) : upRate s = 1/2 ∧ downRate s = 1 := by
  constructor <;> simp only [upRate, downRate] <;> ring

theorem admissible {s : ℝ} (hs : 0<s) (ht : s<1/2) : 0<1-2*s := by linarith

theorem tagged_currents (s : ℝ) :
    current (1/4) s = -s/6 ∧ current (1/2) (1-2*s) = 0 ∧
    current (3/4) s = s/6 := by
  simp only [current]; constructor; · ring
  constructor <;> ring

theorem split_not_identified {s t : ℝ} (hst : s≠t) :
    (upRate s, downRate s) = (upRate t, downRate t) ∧
     current (1/4) s ≠ current (1/4) t := by
  rw [(same_boundary s).1, (same_boundary s).2, (same_boundary t).1, (same_boundary t).2,
      (tagged_currents s).1, (tagged_currents t).1]
  exact ⟨rfl,fun h => hst (by linarith)⟩

end GSD09.BathSplit
