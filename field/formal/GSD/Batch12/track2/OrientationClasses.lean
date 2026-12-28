import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

namespace GSD12.OrientationClasses

/-- Coarse orientation classes are K,H double cosets. Fine classes are right-H fibers gH. -/
def Coarse {G : Type*} [Group G] (K H : Subgroup G) (g u : G) : Prop :=
  ∃ k ∈ K, ∃ h ∈ H, u = k*g*h

def Fine {G : Type*} [Group G] (H : Subgroup G) (g u : G) : Prop :=
  g⁻¹*u ∈ H

theorem coarse_contains_fine {G : Type*} [Group G] (K H : Subgroup G)
    {g u : G} (hf : Fine H g u) : Coarse K H g u := by
  exact ⟨1, K.one_mem, g⁻¹*u, hf, by simp⟩

theorem exact_identifiability_iff {G : Type*} [Group G] (K H : Subgroup G) :
    (∀ g u, Coarse K H g u ↔ Fine H g u) ↔
      (∀ k ∈ K, ∀ g : G, g⁻¹*k*g ∈ H) := by
  constructor
  · intro identify k hk g
    have c : Coarse K H g (k*g) := ⟨k,hk,1,H.one_mem,by simp⟩
    have := (identify g (k*g)).mp c
    simpa [Fine,mul_assoc] using this
  · intro core g u
    constructor
    · rintro ⟨k,hk,h,hh,rfl⟩
      simpa [Fine,mul_assoc] using H.mul_mem (core k hk g) hh
    · exact coarse_contains_fine K H

theorem distinguishing_failure_witness {G : Type*} [Group G] (K H : Subgroup G)
    {k g : G} (hk : k ∈ K) (fail : g⁻¹*k*g ∉ H) :
    Coarse K H g (k*g) ∧ ¬Fine H g (k*g) := by
  refine ⟨⟨k,hk,1,H.one_mem,by simp⟩,?_⟩
  simpa [Fine,mul_assoc] using fail

end GSD12.OrientationClasses
