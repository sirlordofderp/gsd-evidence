import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic.NormNum

/-! BRG-018. Exact output on all finite words, ordinary homogeneous linear
transition and readout maps over a field. Rank is that of the algebraic
span of all prefix residuals, not the cardinality of its generating set. -/
namespace GSD35.WordRank
open FiniteDimensional
variable {A K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def row (f : List A → K) (u v : List A) : K := f (u ++ v)

def rows (f : List A → K) : Submodule K (List A → K) :=
  Submodule.span K (Set.range (row f))

def shift (a : A) : (List A → K) →ₗ[K] (List A → K) where
  toFun x w := x (a :: w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shifted_row (f : List A → K) (u : List A) (a : A) :
    shift a (row f u) = row f (u ++ [a]) := by
  funext v; simp [shift, row, List.append_assoc]

theorem shift_closed (f : List A → K) (a : A) :
    ∀ x ∈ rows f, shift a x ∈ rows f := by
  intro x hx
  refine Submodule.span_induction hx ?_ ?_ ?_ ?_
  · rintro _ ⟨u,rfl⟩
    rw [shifted_row]
    exact Submodule.subset_span ⟨_,rfl⟩
  · rw [map_zero]; exact (rows f).zero_mem
  · intro x y hx hy
    rw [map_add]; exact (rows f).add_mem hx hy
  · intro c y hy
    rw [map_smul]; exact (rows f).smul_mem c hy

def stepWord (T : A → V →ₗ[K] V) : List A → V →ₗ[K] V
  | [] => LinearMap.id
  | a :: w => (stepWord T w).comp (T a)

theorem step_append (T : A → V →ₗ[K] V) (u v : List A) :
    stepWord T (u ++ v) = (stepWord T v).comp (stepWord T u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change (stepWord T (u ++ v)).comp (T a) = (stepWord T v).comp ((stepWord T u).comp (T a))
    rw [ih]; rfl

def Realizes (f : List A → K) (T : A → V →ₗ[K] V) (i : V) (o : V →ₗ[K] K) : Prop :=
  ∀ w, o (stepWord T w i) = f w

def observe (T : A → V →ₗ[K] V) (o : V →ₗ[K] K) : V →ₗ[K] (List A → K) :=
  LinearMap.pi (fun v => o.comp (stepWord T v))

theorem factors_through_states (f : List A → K) (T : A → V →ₗ[K] V)
    (i : V) (o : V →ₗ[K] K) (h : Realizes f T i o) :
    rows f ≤ LinearMap.range (observe T o) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  refine ⟨stepWord T u i, ?_⟩
  funext v
  change o (stepWord T v (stepWord T u i)) = f (u ++ v)
  simpa only [step_append, LinearMap.comp_apply] using h (u ++ v)

theorem dimension_floor [FiniteDimensional K V] (f : List A → K)
    (T : A → V →ₗ[K] V) (i : V) (o : V →ₗ[K] K) (h : Realizes f T i o) :
    FiniteDimensional K (rows f) ∧ finrank K (rows f) ≤ finrank K V := by
  have inc := factors_through_states f T i o h
  exact ⟨Submodule.finiteDimensional_of_le inc,
    (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective inc)).trans
      (LinearMap.finrank_range_le (observe T o))⟩

def canonicalStep (f : List A → K) (a : A) : rows f →ₗ[K] rows f :=
  (shift a).restrict (shift_closed f a)

def prefixState (f : List A → K) (u : List A) : rows f :=
  ⟨row f u, Submodule.subset_span ⟨u,rfl⟩⟩

def readEmpty (f : List A → K) : rows f →ₗ[K] K :=
  (LinearMap.proj ([] : List A)).comp (rows f).subtype

theorem canonical_run (f : List A → K) (v u : List A) :
    stepWord (canonicalStep f) v (prefixState f u) = prefixState f (u ++ v) := by
  induction v generalizing u with
  | nil => simp only [stepWord, LinearMap.id_apply, List.append_nil]
  | cons a v ih =>
    have hs : canonicalStep f a (prefixState f u) = prefixState f (u ++ [a]) :=
      Subtype.ext (shifted_row f u a)
    simp only [stepWord, LinearMap.comp_apply, hs, ih, List.append_assoc, List.singleton_append]

/-- The state space is literally the residual span, so whenever that span
is finite dimensional this realization attains its finite row rank. -/
theorem dimension_attained (f : List A → K) :
    Realizes f (canonicalStep f) (prefixState f []) (readEmpty f) := by
  intro w
  rw [canonical_run]
  change f (([] ++ w) ++ []) = f w
  simp

/-- Coordinate realizations of exactly d freely signed field coordinates. -/
def feasible (f : List A → K) (d : ℕ) : Prop :=
  ∃ (T : A → (Fin d → K) →ₗ[K] (Fin d → K)) (i : Fin d → K)
    (o : (Fin d → K) →ₗ[K] K), Realizes f T i o

theorem minimum_dimension (f : List A → K) [FiniteDimensional K (rows f)] :
    IsLeast {d | feasible f d} (finrank K (rows f)) := by
  constructor
  · let e := (finBasis K (rows f)).equivFun
    refine ⟨fun a => e.conj (canonicalStep f a), e (prefixState f []),
      (readEmpty f).comp e.symm.toLinearMap, ?_⟩
    have hh (w : List A) (x : rows f) :
        stepWord (fun a => e.conj (canonicalStep f a)) w (e x) =
          e (stepWord (canonicalStep f) w x) := by
      induction w generalizing x with
      | nil => rfl
      | cons a w ih =>
        simp only [stepWord, LinearMap.comp_apply, LinearEquiv.conj_apply,
          LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        exact ih _
    intro w
    simpa only [LinearMap.comp_apply, hh, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using (dimension_attained f w)
  · rintro d ⟨T,i,o,h⟩
    simpa only [finrank_fin_fun] using (dimension_floor f T i o h).2

theorem finite_iff_realizable (f : List A → K) :
    FiniteDimensional K (rows f) ↔ ∃ d, feasible f d := by
  constructor
  · intro h
    exact ⟨_, (minimum_dimension f).1⟩
  · rintro ⟨d,T,i,o,h⟩
    exact (dimension_floor f T i o h).1

def geometric (q : ℚ) (w : List Unit) : ℚ := q ^ w.length

theorem geometric_span (q : ℚ) : rows (geometric q) =
    Submodule.span ℚ ({geometric q} : Set (List Unit → ℚ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨q^u.length,?_⟩
    funext v
    simp [row, geometric, pow_add]
  · apply Submodule.span_le.mpr
    intro y hy
    have he : y = geometric q := Set.mem_singleton_iff.mp hy
    subst y
    exact Submodule.subset_span ⟨[], by funext v; simp [row]⟩

theorem geometric_rank_one (q : ℚ) :
    FiniteDimensional ℚ (rows (geometric q)) ∧ finrank ℚ (rows (geometric q)) = 1 := by
  rw [geometric_span]
  refine ⟨inferInstance, finrank_span_singleton ?_⟩
  intro h
  have h0 := congrFun h []
  norm_num [geometric] at h0

/-- A single rational dimension supports infinitely many different future functions. -/
theorem infinite_different_rows :
    Function.Injective (fun n : ℕ => row (geometric 2) (List.replicate n ())) := by
  intro m n h
  apply (pow_right_strictMono (by norm_num : (1:ℚ) < 2)).injective
  simpa [row, geometric] using congrFun h []

/-- A nonnegative, bounded, rank-one law cannot be represented by a
single normalized probabilistic state. In one label a stationary transition
is a 1-by-1 stochastic matrix: its single entry has row sum one. -/
theorem one_stochastic_state_fails :
    (∀ w, 0 ≤ geometric (1/2) w ∧ geometric (1/2) w ≤ 1) ∧
    ¬ ∃ (i t g : ℚ), i = 1 ∧ t = 1 ∧
      ∀ w, i * t^w.length * g = geometric (1/2) w := by
  constructor
  · intro w
    exact ⟨pow_nonneg (by norm_num : (0:ℚ) ≤ 1/2) _,
      pow_le_one _ (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num : (1:ℚ)/2 ≤ 1)⟩
  · rintro ⟨i,t,g,rfl,rfl,h⟩
    have he := h []
    have ha := h [()]
    norm_num [geometric] at he ha
    rw [he] at ha
    norm_num at ha

/-- Rank one does not certify positivity: a genuinely positive-state model
must start in its allowed cone, preserve it at each letter, and output a
nonnegative value on it. Already a single named letter refutes this. -/
theorem rank_one_not_cone_positive {W : Type*} [AddCommGroup W] [Module ℚ W]
    (C : Set W) (T : Unit → W →ₗ[ℚ] W) (i : W) (o : W →ₗ[ℚ] ℚ)
    (hi : i ∈ C) (hT : ∀ x ∈ C, T () x ∈ C) (ho : ∀ x ∈ C, 0 ≤ o x) :
    ¬ Realizes (geometric (-1)) T i o := by
  intro h
  have pos := ho _ (hT _ hi)
  have neg := h [()]
  change o (T () i) = (-1:ℚ)^([()].length) at neg
  norm_num at neg
  rw [neg] at pos
  norm_num at pos

end GSD35.WordRank
