import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic

/-! BRG-038: exact real mixed moments on supplied finite classroom grids. -/
namespace GSD41.GridMoments

open scoped BigOperators Polynomial
noncomputable section

variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]

def jointMoment (v : W → I → ℝ) (mass : W → ℝ) (k : I → ℕ) : ℝ :=
  ∑ w, mass w * ∏ i, (v w i) ^ (k i)

def pointMass (v : W → I → ℝ) (mass : W → ℝ) (x : I → ℝ) : ℝ := by
  classical exact ∑ w, if v w = x then mass w else 0

def selector (g : Finset ℝ) (x : ℝ) : ℝ[X] := Lagrange.basis g id x

/-- Standard one-axis interpolation gives the exact on-grid indicator and
uses powers only from 0 through the size of the axis minus one. -/
theorem axis_selector (g : Finset ℝ) {x y : ℝ} (hx : x ∈ g) (hy : y ∈ g) :
    (selector g x).eval y = (if y = x then 1 else 0) ∧
    (selector g x).eval y = ∑ k ∈ Finset.range g.card, (selector g x).coeff k * y^k := by
  classical
  have inj : Set.InjOn id (↑g : Set ℝ) := fun _ _ _ _ h => h
  have bound : (selector g x).natDegree < g.card := by
    unfold selector
    rw [Lagrange.natDegree_basis inj hx]
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨x,hx⟩) (by decide)
  refine ⟨?_, Polynomial.eval_eq_sum_range' bound y⟩
  by_cases h : y = x
  · subst y
    simpa [selector] using (Lagrange.eval_basis_self inj hx)
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne (s := g) (v := (id : ℝ → ℝ)) (Ne.symm h) hy

/-- All moments are evaluated against one joint sample table. This exact
identity extracts the mass of each supplied grid point by multiplying the
coordinate indicators, then distributing the finite sums. -/
theorem mixed_moment_point (grid : I → Finset ℝ) (v : W → I → ℝ) (mass : W → ℝ)
    (hv : ∀ w i, v w i ∈ grid i) (x : I → ℝ) (hx : ∀ i, x i ∈ grid i) :
    pointMass v mass x =
      ∑ k ∈ Fintype.piFinset (fun i => Finset.range (grid i).card),
        (∏ i, (selector (grid i) (x i)).coeff (k i)) * jointMoment v mass k := by
  classical
  let P := fun i => selector (grid i) (x i)
  have hpoint (w : W) : (∏ i, (P i).eval (v w i)) = if v w = x then 1 else 0 := by
    by_cases h : v w = x
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i _
      exact (axis_selector (grid i) (hx i) (hv w i)).1.trans (if_pos (congrFun h i))
    · rw [if_neg h]
      have hd : ∃ i, v w i ≠ x i := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨i,hi⟩ := hd
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        ((axis_selector (grid i) (hx i) (hv w i)).1.trans (if_neg hi))
  have hpoly (w : W) (i : I) :
      (P i).eval (v w i) = ∑ k ∈ Finset.range (grid i).card, (P i).coeff k * v w i ^ k :=
    (axis_selector (grid i) (hx i) (hv w i)).2
  calc
    pointMass v mass x = ∑ w, mass w * ∏ i, (P i).eval (v w i) := by
      unfold pointMass
      apply Finset.sum_congr rfl
      intro w _
      rw [hpoint]
      by_cases h : v w = x <;> simp [h]
    _ = ∑ w, ∑ k ∈ Fintype.piFinset (fun i => Finset.range (grid i).card),
        (∏ i, (P i).coeff (k i)) * (mass w * ∏ i, v w i ^ k i) := by
      apply Finset.sum_congr rfl
      intro w _
      simp_rw [hpoly]
      rw [Finset.prod_univ_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, jointMoment, P]

/-- Equal bounded mixed moments determine all on-grid joint masses, with
no positivity needed for the algebraic uniqueness. -/
theorem grid_law_unique {V : Type*} [Fintype V]
    (grid : I → Finset ℝ) (v : W → I → ℝ) (v' : V → I → ℝ)
    (m : W → ℝ) (m' : V → ℝ)
    (hv : ∀ w i, v w i ∈ grid i) (hv' : ∀ w i, v' w i ∈ grid i)
    (same : ∀ k ∈ Fintype.piFinset (fun i => Finset.range (grid i).card),
      jointMoment v m k = jointMoment v' m' k)
    (x : I → ℝ) (hx : ∀ i, x i ∈ grid i) :
    pointMass v m x = pointMass v' m' x := by
  classical
  rw [mixed_moment_point grid v m hv x hx, mixed_moment_point grid v' m' hv' x hx]
  exact Finset.sum_congr rfl (fun k hk => congrArg _ (same k hk))

/-- A point occurs iff its aggregated mass is positive. Strict positivity
is required for the support interpretation, not for interpolation. -/
theorem support_iff_positive (v : W → I → ℝ) (m : W → ℝ) (hm : ∀ w, 0 < m w)
    (x : I → ℝ) : (0 < pointMass v m x) ↔ ∃ w, v w = x := by
  classical
  unfold pointMass
  constructor
  · intro h
    by_contra! h'
    have hz : (∑ w, if v w = x then m w else (0 : ℝ)) = 0 := by simp [h']
    exact (ne_of_gt h) hz
  · rintro ⟨w,hw⟩
    apply Finset.sum_pos'
    · intro a _
      split <;> simp [le_of_lt (hm a)]
    · exact ⟨w,Finset.mem_univ w,by simpa [hw] using hm w⟩

def prefixPower (v : W → I → ℝ) (col m : W → ℝ) (x : I → ℝ) (n : ℕ) : ℝ :=
  pointMass v (fun w => m w * col w ^ n) x

/-- The power sums localized to an exact prefix use mixed moments on the
same rows, not moments from different independently sampled coordinates. -/
theorem localized_column_power (grid : I → Finset ℝ) (v : W → I → ℝ) (col m : W → ℝ)
    (hv : ∀ w i, v w i ∈ grid i) (x : I → ℝ) (hx : ∀ i, x i ∈ grid i) (n : ℕ) :
    prefixPower v col m x n =
      ∑ k ∈ Fintype.piFinset (fun i => Finset.range (grid i).card),
        (∏ i, (selector (grid i) (x i)).coeff (k i)) *
          ∑ w, m w * ((∏ i, v w i ^ k i) * col w ^ n) := by
  classical
  unfold prefixPower
  rw [mixed_moment_point grid v _ hv x hx]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  ring

def childMass (v : W → I → ℝ) (col m : W → ℝ) (x : I → ℝ) (y : ℝ) : ℝ := by
  classical exact ∑ w, if v w = x ∧ col w = y then m w else 0

/-- The extension mass for one candidate child is a linear combination of
the first g.card localized powers of the added coordinate. -/
theorem one_column_extension (g : Finset ℝ) (v : W → I → ℝ) (col m : W → ℝ)
    (cover : ∀ w, col w ∈ g) (x : I → ℝ) {y : ℝ} (hy : y ∈ g) :
    childMass v col m x y =
      ∑ n ∈ Finset.range g.card, (selector g y).coeff n * prefixPower v col m x n := by
  classical
  calc
    childMass v col m x y =
        ∑ w, (if v w = x then m w else 0) * (selector g y).eval (col w) := by
      unfold childMass
      apply Finset.sum_congr rfl
      intro w _
      rw [(axis_selector g hy (cover w)).1]
      by_cases a : v w = x <;> by_cases b : col w = y <;> simp [a,b]
    _ = ∑ w, ∑ n ∈ Finset.range g.card,
        (selector g y).coeff n * (if v w = x then m w * col w ^ n else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [(axis_selector g hy (cover w)).2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : v w = x
      · simp only [if_pos h]; ring
      · simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [prefixPower, pointMass, Finset.mul_sum]

/-- Under positive sample masses, pruning zero-mass children exactly
preserves the realized extensions of the supplied prefix. -/
theorem child_support (v : W → I → ℝ) (col m : W → ℝ) (hm : ∀ w, 0 < m w)
    (x : I → ℝ) (y : ℝ) :
    0 < childMass v col m x y ↔ ∃ w, v w = x ∧ col w = y := by
  classical
  unfold childMass
  constructor
  · intro h
    by_contra! h'
    have hz : (∑ w, if v w = x ∧ col w = y then m w else (0 : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      exact if_neg (fun z => h' w z.1 z.2)
    exact (ne_of_gt h) hz
  · rintro ⟨w,hw⟩
    apply Finset.sum_pos'
    · intro a _
      split <;> simp [le_of_lt (hm a)]
    · exact ⟨w,Finset.mem_univ w,by simpa only [if_pos hw] using hm w⟩


end
end GSD41.GridMoments
