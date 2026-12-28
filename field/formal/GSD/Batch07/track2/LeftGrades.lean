import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Image

namespace GSD07.Grades
variable {M : Type} [LeftCancelMonoid M]
def Pre (a b : M) := ∃ c, b=a*c
def Gcd (U : Set M) (d : M) := (∀ u ∈ U, Pre d u) ∧
    ∀ c, (∀ u ∈ U, Pre c u) → Pre c d

theorem scaled_dvd (a x y : M) : Pre (a*x) (a*y) ↔ Pre x y := by
  constructor
  · rintro ⟨c,h⟩; exact ⟨c,mul_left_cancel (h.trans (mul_assoc a x c))⟩
  · rintro ⟨c,rfl⟩; exact ⟨c,(mul_assoc ..).symm⟩

/-- No assumption that d belongs to U. Both stated greatest common left divisors
exist; antisymmetry excludes a unit ambiguity. -/
theorem gcd_equivariant (U : Set M) (a d b : M)
    (anti : ∀ x y : M, Pre x y → Pre y x → x=y)
    (hd : Gcd U d) (hb : Gcd ((fun x => a*x) '' U) b) : b = a*d := by
  obtain ⟨e, rfl⟩ := hb.2 a (by rintro _ ⟨u,_,rfl⟩; exact ⟨u,rfl⟩)
  apply anti
  · apply (scaled_dvd ..).2
    apply hd.2
    intro u hu
    exact (scaled_dvd ..).1 (hb.1 _ ⟨u,hu,rfl⟩)
  · apply hb.2
    rintro _ ⟨u,hu,rfl⟩
    exact (scaled_dvd ..).2 (hd.1 u hu)

def residual (d : M) (U : Set M) := {r : M | d*r ∈ U}

theorem residual_scale (a d : M) (U : Set M) :
    residual (a*d) ((fun x => a*x) '' U) = residual d U := by
  ext r
  change (∃ x ∈ U, a*x=(a*d)*r) ↔ _
  rw [mul_assoc]
  constructor
  · rintro ⟨x,h,eq⟩; change d*r ∈ U; rwa [←mul_left_cancel eq]
  · intro h; exact ⟨_,h,rfl⟩

theorem residual_comp (a d : M) (U : Set M) :
    residual d (residual a U) = residual (a*d) U := by
  ext r; change a*(d*r) ∈ U ↔ (a*d)*r ∈ U
  rw [mul_assoc]

end GSD07.Grades
