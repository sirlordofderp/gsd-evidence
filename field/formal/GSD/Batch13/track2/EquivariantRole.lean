import Mathlib.GroupTheory.GroupAction.Basic

namespace GSD13.EquivariantRole
variable {G X R : Type*} [Group G] [MulAction G X] [MulAction G R]

theorem transfer_unique_iff (x : X) (r : R) :
    (∀ u v : G, u • x = v • x → u • r = v • r) ↔
    (∀ h : G, h • x = x → h • r = r) := by
  constructor
  · intro consistent h hx
    have eq : h • x = (1 : G) • x := by simpa using hx
    simpa using consistent h 1 eq
  · intro fixes u v eq
    have m : (v⁻¹ * u) • x = x := by rw [mul_smul,eq,inv_smul_smul]
    simpa [mul_smul] using congrArg (fun z : R => v • z) (fixes (v⁻¹*u) m)

theorem orbit_role_exists (x : X) (r : R) :
    (∃ f : X → R, ∀ g : G, f (g • x) = g • r) ↔
    (∀ h : G, h • x = x → h • r = r) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    apply (transfer_unique_iff x r).1
    intro u v he
    rw [← hf u, ← hf v, he]
  · intro h
    refine ⟨fun y => if hy : ∃ g : G, g • x = y then hy.choose • r else r, ?_⟩
    intro g
    have hy : ∃ a : G, a • x = g • x := ⟨g,rfl⟩
    simp only [dif_pos hy]
    exact (transfer_unique_iff x r).2 h _ g hy.choose_spec

end GSD13.EquivariantRole
