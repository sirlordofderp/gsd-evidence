import Mathlib.Topology.ContinuousFunction.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! BRG-043, Atlas line 118. The compact quotient is the actual response image,
not the full product, nor the set of raw states. The approximation theorem is
Mathlib's Stone–Weierstrass theorem, not a newly proved analytic result. -/

namespace GSD31.CompactResponses

noncomputable section
open scoped BigOperators
open Set

variable {X I : Type*} [TopologicalSpace X] (tests : I → C(X, ℂ))

def joint : C(X, I → ℂ) :=
  ⟨fun x i => tests i x, continuous_pi (fun i => (tests i).continuous)⟩

abbrev Responses := Set.range (joint tests)

def project : C(X, Responses tests) :=
  ⟨Set.rangeFactorization (joint tests), (joint tests).continuous.subtype_mk _⟩

def coordinate (i : I) : C(Responses tests, ℂ) :=
  ⟨fun y => y.val i, (continuous_apply i).comp continuous_subtype_val⟩

theorem coordinate_pullback (i : I) :
    (coordinate tests i).comp (project tests) = tests i := by
  ext x
  rfl

theorem project_fibers (x y : X) :
    project tests x = project tests y ↔ ∀ i, tests i x = tests i y := by
  constructor
  · intro h i
    exact congrArg (fun r : Responses tests => r.val i) h
  · intro h
    exact Subtype.ext (funext h)

theorem project_quotient [CompactSpace X] : QuotientMap (project tests) :=
  QuotientMap.of_surjective_continuous Set.surjective_onto_range (project tests).continuous

instance responseCompact [CompactSpace X] : CompactSpace (Responses tests) :=
  isCompact_iff_compactSpace.mp (isCompact_range (joint tests).continuous)

theorem compact_hausdorff [CompactSpace X] : CompactSpace (Responses tests) ∧ T2Space (Responses tests) :=
  ⟨inferInstance, inferInstance⟩

def coordinateAlgebra : StarSubalgebra ℂ C(Responses tests, ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range (coordinate tests))

theorem constants_and_conjugates (z : ℂ) {g : C(Responses tests, ℂ)} (hg : g ∈ coordinateAlgebra tests) :
    ContinuousMap.const _ z ∈ coordinateAlgebra tests ∧ star g ∈ coordinateAlgebra tests :=
  ⟨(coordinateAlgebra tests).algebraMap_mem z, star_mem hg⟩

theorem coordinates_separate : (coordinateAlgebra tests).SeparatesPoints := by
  classical
  intro a b hab
  have hdiff : ∃ i, a.val i ≠ b.val i := by
    by_contra! hall
    exact hab (Subtype.ext (funext hall))
  obtain ⟨i, hi⟩ := hdiff
  exact ⟨_, ⟨coordinate tests i,
    StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self i), rfl⟩, hi⟩

theorem uniform_closure [CompactSpace X] : (coordinateAlgebra tests).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    _ (coordinates_separate tests)

/- The limitation is tested on the compact binary product. Each probe reports
one coordinate in complex units. The algebra of all continuous responses there
is not a finite-dimensional complex vector space, and no fixed finite list of
the offered probes separates the full image. -/
abbrev Cube := ℕ → Bool

def bitRead (i : ℕ) : C(Cube, ℂ) :=
  ⟨fun x => if x i then 1 else 0,
   (continuous_of_discreteTopology : Continuous (fun b : Bool => if b then (1 : ℂ) else 0)).comp
    (continuous_apply i)⟩

def spike (n : ℕ) : Cube := fun j => decide (j = n)

theorem cube_reads_independent : LinearIndependent ℂ (coordinate bitRead) := by
  classical
  apply linearIndependent_iff'.2
  intro s g h i hi
  let y := project bitRead (spike i)
  have v := congrArg (fun f : C(Responses bitRead, ℂ) => f y) h
  have ev (j : ℕ) : coordinate bitRead j y = (if j = i then 1 else 0) := by
    simp [y, coordinate, project, joint, bitRead, spike, Set.rangeFactorization]
  simpa [ContinuousMap.sum_apply, ContinuousMap.smul_apply, ev, hi] using v

theorem cube_algebra_not_finite : ¬ Module.Finite ℂ C(Responses bitRead, ℂ) := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) (coordinate bitRead) cube_reads_independent

theorem finite_reads_miss (s : Finset ℕ) :
    ∃ a b : Responses bitRead, a ≠ b ∧ ∀ j ∈ s, coordinate bitRead j a = coordinate bitRead j b := by
  obtain ⟨n, hn⟩ := Infinite.exists_not_mem_finset s
  refine ⟨project bitRead (fun _ => false), project bitRead (spike n), ?_, ?_⟩
  · intro heq
    have h := (project_fibers bitRead _ _).mp heq n
    simp [bitRead, spike] at h
  · intro j hj
    have hji : j ≠ n := fun h => hn (h ▸ hj)
    simp [coordinate, project, joint, bitRead, spike, Set.rangeFactorization, hji]

/- Every finite star-algebra expression takes its origin value on all
sufficiently late spikes. This is not a property of every uniform limit. -/
theorem finite_expression_tail {f : C(Responses bitRead, ℂ)} (hf : f ∈ coordinateAlgebra bitRead) :
    ∀ᶠ n in Filter.atTop, f (project bitRead (spike n)) = f (project bitRead (fun _ => false)) := by
  apply StarAlgebra.adjoin_induction (R := ℂ) (s := Set.range (coordinate bitRead)) (p := fun g => ∀ᶠ n in Filter.atTop, g (project bitRead (spike n)) = g (project bitRead (fun _ => false))) hf
  case mem =>
    intro x hx
    rcases hx with ⟨i, rfl⟩
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    simp [coordinate, project, joint, bitRead, spike, Set.rangeFactorization, ne_of_lt hn]
  case algebraMap => intro r; exact Filter.eventually_of_forall (fun _ => rfl)
  case add =>
    intro x y hx hy
    filter_upwards [hx, hy] with n h k
    simp only [ContinuousMap.add_apply, h, k]
  case mul =>
    intro x y hx hy
    filter_upwards [hx, hy] with n h k
    simp only [ContinuousMap.mul_apply, h, k]
  case star =>
    intro x hx
    filter_upwards [hx] with n h
    simp only [ContinuousMap.star_apply, h]

theorem closure_strictly_needed :
    ∃ f : C(Responses bitRead, ℂ),
      f ∈ (coordinateAlgebra bitRead).topologicalClosure ∧ f ∉ coordinateAlgebra bitRead := by
  letI := TopologicalSpace.metrizableSpaceMetric (Responses bitRead)
  let origin := project bitRead (fun _ => false)
  let f : C(Responses bitRead, ℂ) :=
    ⟨fun x => (dist x origin : ℂ),
     Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
  refine ⟨f, by rw [uniform_closure]; trivial, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := (finite_expression_tail h).exists
  have hz : dist (project bitRead (spike n)) origin = 0 := by
    change ((dist (project bitRead (spike n)) origin : ℝ) : ℂ) = (dist origin origin : ℂ) at hn
    simpa using Complex.ofReal_injective hn
  have heq := (project_fibers bitRead (spike n) (fun _ => false)).mp (dist_eq_zero.mp hz) n
  simp [bitRead, spike] at heq

end
end GSD31.CompactResponses
