import MathlibPrimeRecursiveEvaluation
import Mathlib.Data.Fintype.Card

namespace UCFH.PrimeInterpolation

open UCFH.PrimeRecursiveEvaluation

universe u
variable {K : Type u} [Field K] [Fintype K]

def cubeFintype : (n : Nat) → Fintype (Cube K n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => by
    letI : Fintype (Cube K n) := cubeFintype n
    exact inferInstanceAs (Fintype (K × Cube K n))

def coefficientsFintype : (n : Nat) → Fintype (Coefficients K n)
  | 0 => inferInstanceAs (Fintype K)
  | n + 1 => by
    letI : Fintype (Coefficients K n) := coefficientsFintype n
    exact inferInstanceAs (Fintype (Fin (Fintype.card K) → Coefficients K n))

theorem card_cube (n : Nat) :
    @Fintype.card _ (cubeFintype (K := K) n) = (Fintype.card K) ^ n := by
  induction n with
  | zero => simp [cubeFintype, Cube]
  | succ n ih =>
    letI : Fintype (Cube K n) := cubeFintype n
    change Fintype.card (K × Cube K n) = _
    rw [Fintype.card_prod, ih, pow_succ']

theorem card_coefficients (n : Nat) :
    @Fintype.card _ (coefficientsFintype (K := K) n) =
      (Fintype.card K) ^ ((Fintype.card K) ^ n) := by
  induction n with
  | zero => simp [coefficientsFintype, Coefficients]
  | succ n ih =>
    letI : Fintype (Coefficients K n) := coefficientsFintype n
    change Fintype.card (Fin (Fintype.card K) → Coefficients K n) = _
    rw [Fintype.card_fun, Fintype.card_fin, ih, ← pow_mul, ← pow_succ]

theorem card_eval_table (n : Nat) :
    letI := cubeFintype (K := K) n
    letI := Classical.decEq (Cube K n)
    Fintype.card (Cube K n → K) = (Fintype.card K) ^ ((Fintype.card K) ^ n) := by
  letI := cubeFintype (K := K) n
  classical
  rw [Fintype.card_fun, card_cube]

theorem recursive_evaluation_bijective (n : Nat) :
    Function.Bijective (evaluate (K := K) n) := by
  classical
  letI := cubeFintype (K := K) n
  letI := coefficientsFintype (K := K) n
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨recursive_evaluation_injective n, (card_coefficients n).trans (card_eval_table n).symm⟩

noncomputable def evaluationEquiv (n : Nat) : Coefficients K n ≃ (Cube K n → K) :=
  Equiv.ofBijective _ (recursive_evaluation_bijective n)

noncomputable def interpolate (n : Nat) (f : Cube K n → K) : Coefficients K n :=
  (evaluationEquiv n).symm f

theorem evaluate_interpolate (n : Nat) (f : Cube K n → K) :
    evaluate n (interpolate n f) = f :=
  (evaluationEquiv n).apply_symm_apply f

theorem interpolate_evaluate (n : Nat) (a : Coefficients K n) :
    interpolate n (evaluate n a) = a :=
  (evaluationEquiv n).symm_apply_apply a

#print axioms card_cube
#print axioms card_coefficients
#print axioms card_eval_table
#print axioms recursive_evaluation_bijective
#print axioms evaluate_interpolate
#print axioms interpolate_evaluate

end UCFH.PrimeInterpolation
