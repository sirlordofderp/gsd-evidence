import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.Quotient
import Mathlib.LinearAlgebra.Span
import Mathlib.Tactic.Abel

/-! Stability under translations by a subspace must be tested at all
ambient base points, not solely on points in the subspace itself. -/
namespace GSD41.LocalDifference

theorem descends_iff {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (G : V → V) :
    (∃ g : (V ⧸ W) → V ⧸ W, ∀ x, g (W.mkQ x) = W.mkQ (G x)) ↔
      ∀ (x v : V), v ∈ W → G (x+v) - G x ∈ W := by
  constructor
  · rintro ⟨g,comm⟩ x v hv
    have e : W.mkQ (x+v) = W.mkQ x :=
      (Submodule.Quotient.eq W).mpr (by simpa using hv)
    apply (Submodule.Quotient.eq W).mp
    exact (comm (x+v)).symm.trans ((congrArg g e).trans (comm x))
  · intro all
    let g : (V ⧸ W) → V ⧸ W := Quotient.lift (fun x => W.mkQ (G x)) (by
      intro x y e
      have same : W.mkQ x = W.mkQ y := Quotient.sound e
      have h := all y (x-y) ((Submodule.Quotient.eq W).mp same)
      have add : y + (x-y) = x := by abel
      exact (Submodule.Quotient.eq W).mpr (by simpa only [add] using h))
    exact ⟨g,fun _ => rfl⟩

abbrev F2 := ZMod 2
abbrev X := F2 × F2

def first : X := (1,0)
def second : X := (0,1)
def G (x : X) : X := (x.1*x.2,0)
def W : Submodule F2 X := Submodule.span F2 {second}

theorem mem_W (x : X) : x ∈ W ↔ x.1 = 0 := by
  unfold W
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,h⟩
    simpa [second] using (congrArg Prod.fst h).symm
  · intro h
    refine ⟨x.2,Prod.ext ?_ ?_⟩
    · simp [second,h]
    · simp [second]

theorem local_pass {x v : X} (hx : x ∈ W) (hv : v ∈ W) :
    G (x+v) - G x ∈ W := by
  rw [mem_W] at hx hv ⊢
  change (x.1+v.1)*(x.2+v.2) - x.1*x.2 = 0
  simp [hx,hv]

theorem witness :
    second ∈ W ∧ first ∉ W ∧ G (first+second) - G first = first := by
  refine ⟨(mem_W second).mpr rfl,fun h => one_ne_zero ((mem_W first).mp h),?_⟩
  apply Prod.ext <;> decide

theorem no_descent :
    ¬ ∃ g : (X ⧸ W) → X ⧸ W, ∀ x, g (W.mkQ x) = W.mkQ (G x) := by
  intro descent
  have diff := (descends_iff W G).mp descent first second witness.1
  rw [witness.2.2] at diff
  exact witness.2.1 diff

end GSD41.LocalDifference
