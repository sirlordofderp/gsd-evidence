import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.Wave28

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}
variable [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

def rawProbability (A : V →ₗ[K] V) (m : V →ₗ[K] K) (x : V) : K :=
  m (A x)

def predictedProbability (C : W →ₗ[K] W) (n : W →ₗ[K] K) (y : W) : K :=
  n (C y)

def rawPosterior (A : V →ₗ[K] V) (m : V →ₗ[K] K) (x : V) : V :=
  (rawProbability A m x)⁻¹ • A x

def predictedPosterior (C : W →ₗ[K] W) (n : W →ₗ[K] K) (y : W) : W :=
  (predictedProbability C n y)⁻¹ • C y

theorem branch_intertwines
    (S : V →ₗ[K] W) (A : V →ₗ[K] V) (C : W →ₗ[K] W)
    (h : S.comp A = C.comp S) (x : V) :
    S (A x) = C (S x) := by
  have hx := congrArg (fun f : V →ₗ[K] W => f x) h
  exact hx

theorem branch_probability_agrees
    (S : V →ₗ[K] W) (A : V →ₗ[K] V) (C : W →ₗ[K] W)
    (m : V →ₗ[K] K) (n : W →ₗ[K] K)
    (hbranch : S.comp A = C.comp S) (hnorm : m = n.comp S) (x : V) :
    rawProbability A m x = predictedProbability C n (S x) := by
  unfold rawProbability predictedProbability
  rw [hnorm, LinearMap.comp_apply, branch_intertwines S A C hbranch x]

theorem zero_branch_agrees
    (S : V →ₗ[K] W) (A : V →ₗ[K] V) (C : W →ₗ[K] W)
    (m : V →ₗ[K] K) (n : W →ₗ[K] K)
    (hbranch : S.comp A = C.comp S) (hnorm : m = n.comp S) (x : V) :
    rawProbability A m x = 0 ↔ predictedProbability C n (S x) = 0 := by
  rw [branch_probability_agrees S A C m n hbranch hnorm x]

theorem posterior_commutes
    (S : V →ₗ[K] W) (A : V →ₗ[K] V) (C : W →ₗ[K] W)
    (m : V →ₗ[K] K) (n : W →ₗ[K] K)
    (hbranch : S.comp A = C.comp S) (hnorm : m = n.comp S)
    (x : V) (_legal : rawProbability A m x ≠ 0) :
    S (rawPosterior A m x) = predictedPosterior C n (S x) := by
  unfold rawPosterior predictedPosterior
  rw [map_smul, branch_probability_agrees S A C m n hbranch hnorm x,
    branch_intertwines S A C hbranch x]

theorem raw_posterior_normalized
    (A : V →ₗ[K] V) (m : V →ₗ[K] K)
    (x : V) (legal : rawProbability A m x ≠ 0) :
    m (rawPosterior A m x) = 1 := by
  unfold rawPosterior
  rw [map_smul, smul_eq_mul]
  change (m (A x))⁻¹ * m (A x) = 1
  exact inv_mul_cancel legal

theorem conditioning_preserves_predictive_equivalence
    (S : V →ₗ[K] W) (A : V →ₗ[K] V) (C : W →ₗ[K] W)
    (m : V →ₗ[K] K) (n : W →ₗ[K] K)
    (hbranch : S.comp A = C.comp S) (hnorm : m = n.comp S)
    (x x' : V) (heq : S x = S x') (legal : rawProbability A m x ≠ 0) :
    rawProbability A m x' = rawProbability A m x ∧
      rawProbability A m x' ≠ 0 ∧
      S (rawPosterior A m x) = S (rawPosterior A m x') := by
  have hp : rawProbability A m x' = rawProbability A m x := by
    rw [branch_probability_agrees S A C m n hbranch hnorm x',
      branch_probability_agrees S A C m n hbranch hnorm x, heq]
  have legal' : rawProbability A m x' ≠ 0 := by
    rw [hp]
    exact legal
  refine ⟨hp, legal', ?_⟩
  rw [posterior_commutes S A C m n hbranch hnorm x legal,
      posterior_commutes S A C m n hbranch hnorm x' legal', heq]

#print axioms branch_intertwines
#print axioms branch_probability_agrees
#print axioms zero_branch_agrees
#print axioms posterior_commutes
#print axioms raw_posterior_normalized
#print axioms conditioning_preserves_predictive_equivalence

end UCFH.Wave28
