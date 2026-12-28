import Mathlib.Tactic

namespace GSD11.SectorReports

def Fits {F : Type*} (e : ℝ) (x r : F → ℝ) : Prop := ∀ f, |x f - r f| ≤ e

theorem overlap_iff {F : Type*} (e : ℝ) (x y : F → ℝ) :
    (∃ r, Fits e x r ∧ Fits e y r) ↔ ∀ f, |x f - y f| ≤ 2*e := by
  constructor
  · rintro ⟨r,h,k⟩ f
    obtain ⟨a,b⟩ := abs_le.mp (h f)
    obtain ⟨c,d⟩ := abs_le.mp (k f)
    rw [abs_le]; constructor <;> linarith
  · intro h
    refine ⟨fun f => (x f + y f)/2, ?_, ?_⟩ <;> intro f <;>
      obtain ⟨a,b⟩ := abs_le.mp (h f) <;> dsimp only <;> rw [abs_le] <;> constructor <;> linarith

theorem exact_classifier_iff {M F L : Type*} [Inhabited L] (e : ℝ)
    (obs : M → F → ℝ) (label : M → L) :
    (∃ d : (F → ℝ) → L, ∀ m r, Fits e (obs m) r → d r = label m) ↔
    ∀ m n, label m ≠ label n → ∃ f, 2*e < |obs m f - obs n f| := by
  classical
  constructor
  · rintro ⟨d,hd⟩ m n hne
    by_contra! h
    obtain ⟨r,hm,hn⟩ := (overlap_iff e (obs m) (obs n)).2 h
    exact hne ((hd m r hm).symm.trans (hd n r hn))
  · intro sep
    refine ⟨fun r => if h : ∃ m, Fits e (obs m) r then label h.choose else default, ?_⟩
    intro m r hm
    have h : ∃ k, Fits e (obs k) r := ⟨m,hm⟩
    simp only [dif_pos h]
    by_contra hn
    obtain ⟨f,hf⟩ := sep _ _ hn
    exact (not_lt_of_ge ((overlap_iff e _ _).1 ⟨r,h.choose_spec,hm⟩ f)) hf

end GSD11.SectorReports
