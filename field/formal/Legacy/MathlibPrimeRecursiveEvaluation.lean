import MathlibPrimeReducedEvaluation

namespace UCFH.PrimeRecursiveEvaluation

open BigOperators Polynomial UCFH.PrimeReducedEvaluation

universe u
variable {K : Type u} [Field K] [Fintype K]

noncomputable def rowPolynomial (a : Fin (Fintype.card K) → K) : Polynomial K :=
  ∑ i, Polynomial.monomial i.val (a i)

theorem rowPolynomial_coeff (a : Fin (Fintype.card K) → K) (j : Nat) :
    (rowPolynomial a).coeff j =
      if h : j < Fintype.card K then a ⟨j,h⟩ else 0 := by
  classical
  change Polynomial.lcoeff K j (∑ i : Fin (Fintype.card K), Polynomial.monomial i.val (a i)) = _
  rw [map_sum]
  change (∑ i : Fin (Fintype.card K), (Polynomial.monomial i.val (a i)).coeff j) = _
  by_cases hj : j < Fintype.card K
  · rw [dif_pos hj]
    let i : Fin (Fintype.card K) := ⟨j,hj⟩
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.coeff_monomial, i]
    · intro k _ hk
      have hneq : k.val ≠ j := fun h => hk (Fin.ext h)
      simp [Polynomial.coeff_monomial, hneq, Ne.symm hneq]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro i _
    have hneq : i.val ≠ j := fun h => hj (h ▸ i.isLt)
    simp [Polynomial.coeff_monomial, hneq, Ne.symm hneq]

theorem rowPolynomial_small (a : Fin (Fintype.card K) → K) :
    (rowPolynomial a).natDegree < Fintype.card K := by
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  have hle : (rowPolynomial a).natDegree ≤ Fintype.card K - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [rowPolynomial_coeff, dif_neg]
    omega
  omega

theorem rowPolynomial_injective :
    Function.Injective (rowPolynomial (K := K)) := by
  intro a b h
  funext i
  have he := congrArg (fun f : Polynomial K => f.coeff i.val) h
  change (rowPolynomial a).coeff i.val = (rowPolynomial b).coeff i.val at he
  rw [rowPolynomial_coeff, rowPolynomial_coeff, dif_pos i.isLt, dif_pos i.isLt] at he
  exact he

def Cube (K : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => K × Cube K n

def Coefficients (K : Type u) [Fintype K] : Nat → Type u
  | 0 => K
  | n + 1 => Fin (Fintype.card K) → Coefficients K n

noncomputable def evaluate : (n : Nat) → Coefficients K n → Cube K n → K
  | 0, a, _ => a
  | n + 1, a, (x,t) => (rowPolynomial (fun i => evaluate n (a i) t)).eval x

theorem recursive_evaluation_injective (n : Nat) :
    Function.Injective (evaluate (K := K) n) := by
  induction n with
  | zero =>
    intro a b h
    exact congrFun h PUnit.unit
  | succ n ih =>
    intro a b h
    funext i
    apply ih
    funext t
    let f := rowPolynomial (fun j => evaluate n (a j) t)
    let g := rowPolynomial (fun j => evaluate n (b j) t)
    have hp : f = g := eq_of_small_degree_eval f g (rowPolynomial_small _) (rowPolynomial_small _)
      (fun x => congrFun h (x,t))
    exact congrFun (rowPolynomial_injective hp) i

#print axioms rowPolynomial_coeff
#print axioms rowPolynomial_small
#print axioms rowPolynomial_injective
#print axioms recursive_evaluation_injective

end UCFH.PrimeRecursiveEvaluation
