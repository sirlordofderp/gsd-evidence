import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! T021: rank criterion inside nonempty, strictly positive finite mixture fibers.
    No shared parameters between nodes. -/
namespace GSD26.PositiveMixtures

variable {I J : Type*} [Fintype J]

/-- Finitely many strictly positive coordinates permit a common positive perturbation scale. -/
theorem perturbation_scale (p v : J → ℝ) (hp : ∀ j, 0 < p j) :
    ∃ d : ℝ, 0 < d ∧ ∀ j, 0 < p j + d * v j := by
  classical
  have aux (s : Finset J) :
      ∃ d : ℝ, 0 < d ∧ ∀ j ∈ s, d * (|v j| + 1) ≤ p j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨d, hd, hs⟩ := ih
      have hj : 0 < |v j| + 1 := by linarith [abs_nonneg (v j)]
      let c := p j / (|v j| + 1)
      have hc : 0 < c := div_pos (hp j) hj
      refine ⟨min d c, lt_min hd hc, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (le_div_iff hj).mp (min_le_right d c)
      · have hh : 0 ≤ |v k| + 1 := by linarith [abs_nonneg (v k)]
        exact (mul_le_mul_of_nonneg_right (min_le_left d c) hh).trans (hs k hk)
  obtain ⟨d, hd, hb⟩ := aux Finset.univ
  refine ⟨d, hd, fun j => ?_⟩
  have h1 := hb j (Finset.mem_univ j)
  have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (v j)) hd.le
  linarith [mul_add d |v j| 1, mul_neg d |v j|, mul_one d]

/-- A feasible positive mixture is unique exactly when the posterior columns are independent.
    The proof perturbs a nonzero kernel difference, not an arbitrary signed solution. -/
theorem unique_positive_iff_independent (R : Matrix I J ℝ) (p : J → ℝ)
    (hp : ∀ j, 0 < p j) :
    (∀ q : J → ℝ, (∀ j, 0 < q j) → R.mulVec q = R.mulVec p → q = p) ↔
      LinearIndependent ℝ (fun j => R.transpose j) := by
  classical
  rw [← Matrix.mulVec_injective_iff]
  constructor
  · intro hu x y hxy
    let v := x - y
    have hv : R.mulVec v = 0 := by simp [v, Matrix.mulVec_sub, hxy]
    obtain ⟨d, hd, hpos⟩ := perturbation_scale p v hp
    let q := p + d • v
    have hq : R.mulVec q = R.mulVec p := by
      simp [q, Matrix.mulVec_add, Matrix.mulVec_smul, hv]
    have he : q = p := hu q hpos hq
    funext j
    have hj := congrFun he j
    change p j + d * (x j - y j) = p j at hj
    have hz : d * (x j - y j) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd.ne')
  · intro h q _ hq
    exact h hq

/-- The linear direction space of the affine hull of the positive fiber, based at p. -/
def directions (R : Matrix I J ℝ) (p : J → ℝ) : Submodule ℝ (J → ℝ) :=
  Submodule.span ℝ {v | ∃ q : J → ℝ, (∀ j, 0 < q j) ∧ R.mulVec q = R.mulVec p ∧ v = q - p}

/-- Strict positivity removes no affine directions from a nonempty solution fiber. -/
theorem direction_space (R : Matrix I J ℝ) (p : J → ℝ) (hp : ∀ j, 0 < p j) :
    directions R p = LinearMap.ker R.mulVecLin := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨q, _, he, rfl⟩
    change R.mulVec (q - p) = 0
    rw [Matrix.mulVec_sub, he, sub_self]
  · intro v hv
    change R.mulVec v = 0 at hv
    obtain ⟨d, hd, hpos⟩ := perturbation_scale p v hp
    have hm : d • v ∈ directions R p := by
      apply Submodule.subset_span
      refine ⟨p + d • v, hpos, ?_, ?_⟩
      · simp [Matrix.mulVec_add, Matrix.mulVec_smul, hv]
      · simp
    have hi := (directions R p).smul_mem d⁻¹ hm
    simpa [smul_smul, hd.ne'] using hi

theorem local_dimension (R : Matrix I J ℝ) (p : J → ℝ) (hp : ∀ j, 0 < p j) :
    FiniteDimensional.finrank ℝ (directions R p) = Fintype.card J - R.rank := by
  rw [direction_space R p hp]
  have he := R.mulVecLin.finrank_range_add_finrank_ker
  rw [FiniteDimensional.finrank_pi] at he
  change FiniteDimensional.finrank ℝ (LinearMap.ker R.mulVecLin) =
    Fintype.card J - FiniteDimensional.finrank ℝ (LinearMap.range R.mulVecLin)
  omega

/-- With one independently varying direction space at each node, dimensions add. -/
theorem independent_parameter_dimension {N : Type*} [Fintype N]
    (R : N → Matrix I J ℝ) (p : N → J → ℝ) (hp : ∀ n j, 0 < p n j) :
    FiniteDimensional.finrank ℝ (∀ n, directions (R n) (p n)) =
      ∑ n, (Fintype.card J - (R n).rank) := by
  rw [FiniteDimensional.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro n _
  exact local_dimension (R n) (p n) (hp n)

/-- Positive mixtures at distinct labeled node/action pairs can be chosen independently.
    The criterion requires one compatible positive reference at every node. -/
theorem family_unique_iff_independent {N : Type*} (R : N → Matrix I J ℝ)
    (p : N → J → ℝ) (hp : ∀ n j, 0 < p n j) :
    (∀ q : N → J → ℝ, (∀ n j, 0 < q n j) →
        (∀ n, (R n).mulVec (q n) = (R n).mulVec (p n)) → q = p) ↔
      ∀ n, LinearIndependent ℝ (fun j => (R n).transpose j) := by
  classical
  constructor
  · intro hu n
    apply (unique_positive_iff_independent (R n) (p n) (hp n)).mp
    intro t ht hrt
    let q := Function.update p n t
    have hqpos : ∀ k j, 0 < q k j := by
      intro k j
      by_cases h : k = n
      · subst k; simpa [q] using ht j
      · simpa [q, h] using hp k j
    have hqr : ∀ k, (R k).mulVec (q k) = (R k).mulVec (p k) := by
      intro k
      by_cases h : k = n
      · subst k; simpa [q] using hrt
      · simp [q, h]
    simpa [q] using congrFun (hu q hqpos hqr) n
  · intro h q hq hr
    funext n
    exact (unique_positive_iff_independent (R n) (p n) (hp n)).mpr (h n) (q n) (hq n) (hr n)

end GSD26.PositiveMixtures
