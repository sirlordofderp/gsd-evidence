import Mathlib.GroupTheory.GroupAction.Basic

namespace GSD13.StableRole
variable {G X : Type*} [Group G] [MulAction G X]
def Same (menu : G → Prop) (x y : X) : Prop :=
  ∀ (g w : G), menu w → (w • (g • x) = g • x ↔ w • (g • y) = g • y)

theorem moved_test (g w : G) (x : X) :
    w • (g • x) = g • x ↔ (g⁻¹ * w * g) • x = x := by
  constructor
  · intro h
    simpa [mul_smul] using congrArg (fun z : X => g⁻¹ • z) h
  · intro h
    simpa [mul_smul] using congrArg (fun z : X => g • z) h

theorem saturated_signature (menu : G → Prop) (x y : X) :
    Same menu x y ↔ ∀ t : G, (∃ g w : G, menu w ∧ t = g⁻¹ * w * g) →
    (t • x = x ↔ t • y = y) := by
  constructor
  · intro h t ht
    obtain ⟨g,w,hw,rfl⟩ := ht
    exact (moved_test g w x).symm.trans ((h g w hw).trans (moved_test g w y))
  · intro h g w hw
    exact (moved_test g w x).trans ((h _ ⟨g,w,hw,rfl⟩).trans (moved_test g w y).symm)

theorem stable (menu : G → Prop) (x y : X) (k : G) (h : Same menu x y) :
    Same menu (k • x) (k • y) := by
  intro g w hw
  simpa [mul_smul] using h (g*k) w hw

theorem any_record_refines {S : Type*} (menu : G → Prop) (save : X → S)
    (advance : G → S → S) (test : G → S → Prop)
    (moves : ∀ (g : G) (x : X), save (g • x) = advance g (save x))
    (reads : ∀ (w : G) (x : X), menu w → (test w (save x) ↔ w • x = x))
    {x y : X} (h : save x = save y) : Same menu x y := by
  intro g w hw
  have e : save (g • x) = save (g • y) := by rw [moves, moves, h]
  exact (reads w _ hw).symm.trans (e ▸ reads w (g • y) hw)

end GSD13.StableRole
