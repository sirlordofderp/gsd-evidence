import MathlibAffineFactors
import MathlibActualFiltration

namespace UCFH.FiltrationStops

open UCFH.AffineFactors UCFH.ActualFiltration
set_option maxHeartbeats 1000000
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem degreeSpace_zero :
    degreeSpace (K := K) (V := V) 0 =
      Submodule.span K ({(fun _ : V => (1 : K))} : Set (V → K)) := by
  apply le_antisymm
  · change Submodule.span K
      {g : V → K | ∃ xs : List (Factor K V), xs.length ≤ 0 ∧ g = evalProduct xs} ≤
      Submodule.span K ({(fun _ : V => (1 : K))} : Set (V → K))
    refine Submodule.span_le.2 ?_
    intro g hg
    rcases hg with ⟨xs, hlen, rfl⟩
    cases xs with
    | nil =>
      apply Submodule.subset_span
      change (fun _ : V => (1 : K)) ∈ ({(fun _ : V => (1 : K))} : Set (V → K))
      exact Set.mem_singleton _
    | cons a xs =>
      exact False.elim (by simpa using hlen)
  · change Submodule.span K ({(fun _ : V => (1 : K))} : Set (V → K)) ≤
      Submodule.span K {g : V → K | ∃ xs : List (Factor K V), xs.length ≤ 0 ∧ g = evalProduct xs}
    refine Submodule.span_le.2 ?_
    intro g hg
    have he := Set.mem_singleton_iff.mp hg
    subst g
    exact Submodule.subset_span ⟨[], Nat.le_refl 0, rfl⟩

def constants : Submodule K (V → K) where
  carrier := {f | ∀ x, f x = f 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro f g hf hg x
    change ∀ y, f y = f 0 at hf
    change ∀ y, g y = g 0 at hg
    change f x + g x = f 0 + g 0
    rw [hf x, hg x]
  smul_mem' := by
    intro a f hf x
    change ∀ y, f y = f 0 at hf
    change a * f x = a * f 0
    rw [hf x]

theorem degree_zero_constant (f : V → K) (hf : f ∈ degreeSpace 0) (x : V) :
    f x = f 0 := by
  rw [degreeSpace_zero] at hf
  have hle : Submodule.span K ({(fun _ : V => (1 : K))} : Set (V → K)) ≤
      constants (K := K) (V := V) := by
    refine Submodule.span_le.2 ?_
    intro g hg
    have he := Set.mem_singleton_iff.mp hg
    subst g
    exact fun _ => rfl
  have h := hle hf
  change ∀ y, f y = f 0 at h
  exact h x

theorem bottom_period_iff (f : V → K) (v : V)
    (hv : derivative v f ∈ degreeSpace 0) :
    derivative v f 0 = 0 ↔ ∀ x, f (x + v) = f x := by
  constructor
  · intro h x
    have e := (degree_zero_constant (derivative v f) hv x).trans h
    change f (x + v) - f x = 0 at e
    exact sub_eq_zero.mp e
  · intro h
    change f (0 + v) - f 0 = 0
    exact sub_eq_zero.mpr (h 0)

theorem initial_candidate (d : ℕ) (f : V → K)
    (hf : f ∈ degreeSpace (d + 2)) (v : V) :
    v ∈ candidates d f := by
  change derivative v f ∈ degreeSpace (d + 1)
  exact derivative_mem (d + 1) v f hf

theorem zero_layer_next_period_iff (f : V → K) (v : candidates 0 f) :
    (v ∈ nextCandidates 0 f ∧ derivative (v : V) f 0 = 0) ↔
      ∀ x, f (x + (v : V)) = f x := by
  constructor
  · intro h
    have hv := (mem_nextCandidates 0 f v).mp h.1
    exact (bottom_period_iff f (v : V) hv).mp h.2
  · intro h
    have he : derivative (v : V) f = 0 := by
      funext x
      change f (x + (v : V)) - f x = 0
      exact sub_eq_zero.mpr (h x)
    constructor
    · apply (mem_nextCandidates 0 f v).mpr
      rw [he]
      exact (degreeSpace (K := K) (V := V) 0).zero_mem
    · exact congrFun he (0 : V)

#print axioms degreeSpace_zero
#print axioms degree_zero_constant
#print axioms bottom_period_iff
#print axioms initial_candidate
#print axioms zero_layer_next_period_iff

end UCFH.FiltrationStops
