import Mathlib.LinearAlgebra.Basic

namespace GSD6.Stem88
variable {R X Y G : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y]

/-- First letter acts first. -/
def run (A : G → X →ₗ[R] X) : List G → X →ₗ[R] X
  | [] => LinearMap.id
  | g :: w => (run A w).comp (A g)

def silent (A : G → X →ₗ[R] X) (T : X →ₗ[R] Y) : Submodule R X :=
  ⨅ w : List G, LinearMap.ker (T.comp (run A w))

theorem silent_iff (A : G → X →ₗ[R] X) (T : X →ₗ[R] Y) (x : X) :
    x ∈ silent A T ↔ ∀ w, T (run A w x) = 0 := by
  simp only [silent,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]

theorem silent_in_kernel (A : G → X →ₗ[R] X) (T : X →ₗ[R] Y) :
    silent A T ≤ LinearMap.ker T := fun _ h => (silent_iff _ _ _).mp h []

theorem silent_invariant (A : G → X →ₗ[R] X) (T : X →ₗ[R] Y) (g : G) (x : X)
    (h : x ∈ silent A T) : A g x ∈ silent A T :=
  (silent_iff _ _ _).mpr fun w => (silent_iff _ _ _).mp h (g::w)

theorem largest (A : G → X →ₗ[R] X) (T : X →ₗ[R] Y) (S : Submodule R X)
    (hk : S ≤ LinearMap.ker T) (hi : ∀ g, ∀ x ∈ S, A g x ∈ S) :
    S ≤ silent A T := by
  intro x hx
  apply (silent_iff _ _ _).mpr
  intro w
  induction w generalizing x with
  | nil => exact hk hx
  | cons g _ ih => exact ih (hi g x hx)

/-- Arbitrary interleavings: each step is a licensed operator application or insertion of a defect. -/
inductive Reach (A : G → X →ₗ[R] X) (E : Submodule R X) : X → Prop
  | zero : Reach A E 0
  | act {x} (h : Reach A E x) (g : G) : Reach A E (A g x)
  | inject {x} (h : Reach A E x) (e : X) (he : e ∈ E) : Reach A E (x+e)

theorem all_traces_iff (A : G → X →ₗ[R] X) (T : X →ₗ[R] Y) (E : Submodule R X) :
    (∀ x, Reach A E x → T x = 0) ↔ E ≤ silent A T := by
  constructor
  · intro h x hx
    apply (silent_iff _ _ _).mpr
    intro w
    have hw (u : List G) (z : X) (hr : Reach A E z) : Reach A E (run A u z) := by
      induction u generalizing z with
      | nil => exact hr
      | cons g _ ih => exact ih _ (Reach.act hr g)
    exact h _ (hw w x (by simpa using Reach.inject (Reach.zero : Reach A E 0) x hx))
  · intro h x hx
    apply silent_in_kernel A T
    induction hx with
    | zero => exact (silent A T).zero_mem
    | act _ g ih => exact silent_invariant A T g _ ih
    | inject _ e he ih => exact (silent A T).add_mem ih (h he)

end GSD6.Stem88
#print axioms GSD6.Stem88.silent_iff
#print axioms GSD6.Stem88.silent_in_kernel
#print axioms GSD6.Stem88.silent_invariant
#print axioms GSD6.Stem88.largest
#print axioms GSD6.Stem88.all_traces_iff
