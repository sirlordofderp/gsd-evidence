import Mathlib.GroupTheory.GroupAction.Basic

/- T032: apply to the single orbit, not to a history set with several orbits. -/
namespace GSD6.OrbitChoice
variable {G X R : Type} [Group G] [MulAction G X] [MulAction G R]

theorem equivariant_choice_iff_fixed (base : X) (transitiveFrom : ∀ x : X, ∃ g : G, g • base = x)
    (allowed : X → R → Prop)
    (transport : ∀ (g : G) x r, allowed x r → allowed (g • x) (g • r)) :
    (∃ choose : X → R, (∀ x, allowed x (choose x)) ∧
      ∀ (g : G) x, choose (g • x) = g • choose x) ↔
    ∃ r, allowed base r ∧ ∀ g : G, g • base = base → g • r = r := by
  classical
  constructor
  · rintro ⟨f,hf,heq⟩
    exact ⟨f base, hf _, fun g h => (heq g base).symm.trans (congrArg f h)⟩
  · rintro ⟨r,hr,hfix⟩
    let rep (x : X) : G := (transitiveFrom x).choose
    have hs (x : X) : rep x • base = x := (transitiveFrom x).choose_spec
    have agree (g h : G) (eqv : g • base = h • base) : g • r = h • r := by
      have fixBase : (h⁻¹ * g) • base = base := by simpa [mul_smul, eqv]
      have eqr := congrArg (fun z : R => h • z) (hfix _ fixBase)
      simpa [mul_smul] using eqr
    refine ⟨fun x => rep x • r, fun x => ?_, fun g x => ?_⟩
    · simpa only [hs x] using transport (rep x) base r hr
    · rw [← mul_smul]
      exact agree _ _ (by rw [hs, mul_smul, hs])
#print axioms equivariant_choice_iff_fixed
end GSD6.OrbitChoice
