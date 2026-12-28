import MathlibPrimeInterpolation

namespace UCFH.PrimeEvaluationLinear

open BigOperators Polynomial
open UCFH.PrimeRecursiveEvaluation UCFH.PrimeInterpolation

universe u
variable {K : Type u} [Field K] [Fintype K]

abbrev Index (K : Type u) [Fintype K] (n : Nat) := Cube (Fin (Fintype.card K)) n
abbrev Table (K : Type u) [Fintype K] (n : Nat) := Index K n → K

def ofTable : (n : Nat) → Table K n → Coefficients K n
  | 0, a => a PUnit.unit
  | n+1, a => fun i => ofTable n (fun t => a (i,t))

def toTable : (n : Nat) → Coefficients K n → Table K n
  | 0, a, _ => a
  | n+1, a, (i,t) => toTable n (a i) t

theorem ofTable_toTable (n : Nat) (a : Coefficients K n) :
    ofTable n (toTable n a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    exact ih (a i)

theorem toTable_ofTable (n : Nat) (a : Table K n) :
    toTable n (ofTable n a) = a := by
  induction n with
  | zero =>
    funext t
    cases t
    rfl
  | succ n ih =>
    funext t
    rcases t with ⟨i,t⟩
    exact congrFun (ih (fun s => a (i,s))) t

def curryEquiv (n : Nat) : Table K n ≃ Coefficients K n where
  toFun := ofTable n
  invFun := toTable n
  left_inv := toTable_ofTable n
  right_inv := ofTable_toTable n

def evalTable : (n : Nat) → Table K n → Cube K n → K
  | 0, a, _ => a PUnit.unit
  | n+1, a, (x,t) => ∑ i : Fin (Fintype.card K),
    evalTable n (fun s => a (i,s)) t * x ^ i.val

theorem eval_rowPolynomial (a : Fin (Fintype.card K) → K) (x : K) :
    (rowPolynomial a).eval x = ∑ i : Fin (Fintype.card K), a i * x ^ i.val := by
  unfold rowPolynomial
  rw [Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_monomial]

theorem evalTable_agrees (n : Nat) (a : Table K n) :
    evalTable n a = evaluate n (ofTable n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rcases z with ⟨x,t⟩
    change (∑ i : Fin (Fintype.card K), evalTable n (fun s => a (i,s)) t * x ^ i.val) =
      (rowPolynomial (fun i => evaluate n (ofTable n (fun s => a (i,s))) t)).eval x
    rw [eval_rowPolynomial]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]

theorem evalTable_add (n : Nat) (a b : Table K n) :
    evalTable n (a+b) = evalTable n a + evalTable n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rcases z with ⟨x,t⟩
    change (∑ i : Fin (Fintype.card K),
      evalTable n ((fun s => a (i,s)) + (fun s => b (i,s))) t * x ^ i.val) =
      (∑ i : Fin (Fintype.card K), evalTable n (fun s => a (i,s)) t * x ^ i.val) +
      (∑ i : Fin (Fintype.card K), evalTable n (fun s => b (i,s)) t * x ^ i.val)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    change ((evalTable n (fun s => a (i,s)) t) + (evalTable n (fun s => b (i,s)) t)) * x ^ i.val = _
    exact add_mul _ _ _

theorem evalTable_smul (n : Nat) (k : K) (a : Table K n) :
    evalTable n (k • a) = k • evalTable n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rcases z with ⟨x,t⟩
    change (∑ i : Fin (Fintype.card K), evalTable n (k • (fun s => a (i,s))) t * x ^ i.val) =
      k * ∑ i : Fin (Fintype.card K), evalTable n (fun s => a (i,s)) t * x ^ i.val
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    change (k * _) * _ = k * (_ * _)
    exact mul_assoc _ _ _

def evalLinear (n : Nat) : Table K n →ₗ[K] (Cube K n → K) where
  toFun := evalTable n
  map_add' := evalTable_add n
  map_smul' := evalTable_smul n

noncomputable def evalEquiv (n : Nat) : Table K n ≃ₗ[K] (Cube K n → K) :=
  LinearEquiv.ofBijective (evalLinear n) (by
    have he : (evalLinear n : Table K n → (Cube K n → K)) =
        (evaluate n) ∘ (curryEquiv n) := funext (evalTable_agrees n)
    rw [he]
    exact (recursive_evaluation_bijective n).comp (curryEquiv n).bijective)

def atIndex (n : Nat) (i : Index K n) : Table K n →ₗ[K] K where
  toFun := fun a => a i
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

noncomputable def coefficientLinear (n : Nat) (i : Index K n) :
    (Cube K n → K) →ₗ[K] K :=
  (atIndex n i).comp (evalEquiv n).symm.toLinearMap

theorem coefficient_evaluate (n : Nat) (i : Index K n) (a : Table K n) :
    coefficientLinear n i (evalLinear n a) = a i := by
  change ((evalEquiv n).symm ((evalEquiv n) a)) i = a i
  rw [LinearEquiv.symm_apply_apply]

def truncatedTable (n d : Nat) (weight : Index K n → Nat) : Submodule K (Table K n) where
  carrier := {a | ∀ i, d < weight i → a i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb i hi
    change a i + b i = 0
    rw [ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro k a ha i hi
    change k * a i = 0
    rw [ha i hi, mul_zero]

theorem mem_truncated_image_iff (n d : Nat) (weight : Index K n → Nat)
    (f : Cube K n → K) :
    f ∈ (truncatedTable n d weight).map (evalLinear n) ↔
      ∀ i, d < weight i → coefficientLinear n i f = 0 := by
  constructor
  · rintro hf i hi
    rcases Submodule.mem_map.mp hf with ⟨a,ha,rfl⟩
    exact (coefficient_evaluate n i a).trans (ha i hi)
  · intro hf
    refine Submodule.mem_map.mpr ⟨(evalEquiv n).symm f, hf, ?_⟩
    exact (evalEquiv n).apply_symm_apply f

#print axioms evalTable_agrees
#print axioms evalTable_add
#print axioms evalTable_smul
#print axioms evalEquiv
#print axioms coefficient_evaluate
#print axioms mem_truncated_image_iff

end UCFH.PrimeEvaluationLinear
