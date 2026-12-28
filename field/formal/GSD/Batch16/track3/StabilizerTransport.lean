import Mathlib.GroupTheory.GroupAction.Basic

namespace GSD.B16.StabilizerTransport

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

theorem orbit_value_unique (x : X) (y : Y)
    (fix : ∀ k : G, k • x = x → k • y = y) (g h : G) (eqx : g • x = h • x) :
    g • y = h • y := by
  have hx : (h⁻¹ * g) • x = x := by simp [mul_smul, eqx]
  have hy := congrArg (fun z : Y => h • z) (fix _ hx)
  simpa [mul_smul] using hy

theorem orbit_descent_iff (x : X) (y : Y) :
    (∃ f : X → Y, ∀ g : G, f (g • x) = g • y) ↔
    ∀ k : G, k • x = x → k • y = y := by
  constructor
  · rintro ⟨f, hf⟩ k hk
    have h0 : f x = y := by simpa using hf (1 : G)
    rw [← hf, hk, h0]
  · intro hfix
    classical
    refine ⟨fun z => if e : ∃ g : G, g • x = z then e.choose • y else y, ?_⟩
    intro g
    have e : ∃ k : G, k • x = g • x := ⟨g, rfl⟩
    dsimp only
    rw [dif_pos e]
    exact orbit_value_unique x y hfix _ _ e.choose_spec

end GSD.B16.StabilizerTransport
