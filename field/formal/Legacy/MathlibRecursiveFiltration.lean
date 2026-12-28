import MathlibAffineFactors
import MathlibDegreeQuotient
import MathlibActualFiltration
import MathlibBottom

namespace UCFH.RecursiveFiltration

open UCFH.AffineFactors UCFH.DegreeQuotient UCFH.FiltrationStops
set_option maxHeartbeats 1000000

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def layerZero (d : ℕ) (f : V → K) (v : V) : Prop :=
  symbol (K := K) (V := V) d (derivative v f) = 0

-- A starting degree of d+1 means visiting quotient layers d,...,0,
-- and finally testing the remaining constant derivative.
def passes (f : V → K) (v : V) : ℕ → Prop
  | 0 => layerZero 0 f v ∧ derivative v f 0 = 0
  | d + 1 => layerZero (d + 1) f v ∧ passes f v d

theorem period_derivative_zero (f : V → K) (v : V)
    (h : ∀ x, f (x + v) = f x) : derivative v f = 0 := by
  funext x
  change f (x + v) - f x = 0
  exact sub_eq_zero.mpr (h x)

theorem layerZero_iff (d : ℕ) (f : V → K) (v : V) :
    layerZero d f v ↔ derivative v f ∈ degreeSpace d :=
  derivative_symbol_zero_iff (K := K) (V := V) d f v

theorem passes_iff_period_of_mem (d : ℕ) (f : V → K) (v : V)
    (hc : derivative v f ∈ degreeSpace (d + 1)) :
    passes f v d ↔ ∀ x, f (x + v) = f x := by
  induction d with
  | zero =>
    change (layerZero 0 f v ∧ derivative v f 0 = 0) ↔ _
    rw [layerZero_iff]
    constructor
    · intro h
      exact (bottom_period_iff f v h.1).mp h.2
    · intro h
      have hz := period_derivative_zero f v h
      constructor
      · rw [hz]
        exact (degreeSpace (K := K) (V := V) 0).zero_mem
      · exact congrFun hz (0 : V)
  | succ d ih =>
    change (layerZero (d + 1) f v ∧ passes f v d) ↔ _
    rw [layerZero_iff]
    constructor
    · intro h
      exact (ih h.1).mp h.2
    · intro h
      have hz := period_derivative_zero f v h
      have hnext : derivative v f ∈ degreeSpace (d + 1) := by
        rw [hz]
        exact (degreeSpace (K := K) (V := V) (d + 1)).zero_mem
      exact ⟨hnext, (ih hnext).mpr h⟩

theorem passes_iff_period_from_initial (d : ℕ) (f : V → K)
    (hf : f ∈ degreeSpace (d + 2)) (v : V) :
    passes f v d ↔ ∀ x, f (x + v) = f x :=
  passes_iff_period_of_mem d f v (derivative_mem (d + 1) v f hf)

-- This Boolean control loop does not assume quotient zero tests are computable.
-- A correct representation or oracle supplies them.
def runChecks (test : ℕ → Bool) (bottom : Bool) : ℕ → Bool
  | 0 => test 0 && bottom
  | d + 1 => test (d + 1) && runChecks test bottom d

theorem runChecks_iff_passes (f : V → K) (v : V)
    (test : ℕ → Bool) (bottom : Bool)
    (ht : ∀ j, test j = true ↔ layerZero j f v)
    (hb : bottom = true ↔ derivative v f 0 = 0) (d : ℕ) :
    runChecks test bottom d = true ↔ passes f v d := by
  induction d with
  | zero => simp only [runChecks, passes, Bool.and_eq_true, ht, hb]
  | succ d ih => simp only [runChecks, passes, Bool.and_eq_true, ht, ih]

theorem runChecks_correct (d : ℕ) (f : V → K)
    (hf : f ∈ degreeSpace (d + 2)) (v : V)
    (test : ℕ → Bool) (bottom : Bool)
    (ht : ∀ j, test j = true ↔ layerZero j f v)
    (hb : bottom = true ↔ derivative v f 0 = 0) :
    runChecks test bottom d = true ↔ ∀ x, f (x + v) = f x :=
  (runChecks_iff_passes f v test bottom ht hb d).trans
    (passes_iff_period_from_initial d f hf v)

#print axioms period_derivative_zero
#print axioms layerZero_iff
#print axioms passes_iff_period_of_mem
#print axioms passes_iff_period_from_initial
#print axioms runChecks_iff_passes
#print axioms runChecks_correct

end UCFH.RecursiveFiltration
