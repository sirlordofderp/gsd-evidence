import MathlibAffineFactors
import MathlibDegreeQuotient

namespace UCFH.ActualFiltration

open UCFH.AffineFactors UCFH.DegreeQuotient
set_option maxHeartbeats 1000000

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem degreeSpace_mono {a b : ℕ} (h : a ≤ b) :
    degreeSpace (K := K) (V := V) a ≤ degreeSpace (K := K) (V := V) b := by
  change Submodule.span K
    {g : V → K | ∃ xs : List (Factor K V), xs.length ≤ a ∧ g = evalProduct xs} ≤
    degreeSpace (K := K) (V := V) b
  refine Submodule.span_le.2 ?_
  intro g hg
  rcases hg with ⟨xs, ha, rfl⟩
  exact Submodule.subset_span ⟨xs, ha.trans h, rfl⟩

theorem shift_mem (d : ℕ) (v : V) (f : V → K)
    (hf : f ∈ degreeSpace (d + 1)) : shift v f ∈ degreeSpace (d + 1) := by
  have hlow : shift v f - f ∈ degreeSpace (K := K) (V := V) d :=
    shift_sub_mem d v f hf
  have hhigh : shift v f - f ∈ degreeSpace (K := K) (V := V) (d + 1) :=
    degreeSpace_mono (K := K) (V := V) (Nat.le_succ d) hlow
  have hsum := (degreeSpace (K := K) (V := V) (d + 1)).add_mem hhigh hf
  rw [sub_add_cancel] at hsum
  exact hsum

theorem derivative_zero (f : V → K) : derivative (0 : V) f = 0 := by
  funext x
  change f (x + 0) - f x = 0
  rw [add_zero, sub_self]

theorem derivative_neg (v : V) (f : V → K) :
    derivative (-v) f = -shift (-v) (derivative v f) := by
  funext x
  change f (x + (-v)) - f x = -(f ((x + (-v)) + v) - f (x + (-v)))
  have hc : (x + (-v)) + v = x := by simp [add_assoc]
  rw [hc, neg_sub]

def candidates (d : ℕ) (f : V → K) : AddSubgroup V where
  carrier := {v | derivative v f ∈ degreeSpace (d + 1)}
  zero_mem' := by
    change derivative (0 : V) f ∈ degreeSpace (d + 1)
    rw [derivative_zero]
    exact (degreeSpace (K := K) (V := V) (d + 1)).zero_mem
  add_mem' := by
    intro v w hv hw
    change derivative v f ∈ degreeSpace (d + 1) at hv
    change derivative w f ∈ degreeSpace (d + 1) at hw
    change derivative (v + w) f ∈ degreeSpace (d + 1)
    rw [derivative_cocycle]
    exact (degreeSpace (K := K) (V := V) (d + 1)).add_mem hv
      (shift_mem d v (derivative w f) hw)
  neg_mem' := by
    intro v hv
    change derivative v f ∈ degreeSpace (d + 1) at hv
    change derivative (-v) f ∈ degreeSpace (d + 1)
    rw [derivative_neg]
    exact (degreeSpace (K := K) (V := V) (d + 1)).neg_mem
      (shift_mem d (-v) (derivative v f) hv)

def candidateSymbol (d : ℕ) (f : V → K) :
    candidates d f →+ ((V → K) ⧸ degreeSpace (K := K) (V := V) d) where
  toFun v := symbol (K := K) (V := V) d (derivative (K := K) (V := V) (v : V) f)
  map_zero' := by
    change symbol (K := K) (V := V) d (derivative (K := K) (V := V) (0 : V) f) = 0
    rw [derivative_zero, map_zero]
  map_add' := by
    intro v w
    change symbol (K := K) (V := V) d (derivative (K := K) (V := V) ((v : V) + (w : V)) f) =
      symbol (K := K) (V := V) d (derivative (K := K) (V := V) (v : V) f) +
        symbol (K := K) (V := V) d (derivative (K := K) (V := V) (w : V) f)
    have hv : derivative (v : V) f ∈ degreeSpace (d + 1) := v.property
    have hw : derivative (w : V) f ∈ degreeSpace (d + 1) := w.property
    exact derivative_symbol_add (K := K) (V := V) d f (v : V) (w : V) hv hw

def nextCandidates (d : ℕ) (f : V → K) : AddSubgroup (candidates d f) :=
  (candidateSymbol d f).ker

theorem mem_nextCandidates (d : ℕ) (f : V → K) (v : candidates d f) :
    v ∈ nextCandidates d f ↔ derivative (v : V) f ∈ degreeSpace d := by
  rw [nextCandidates, AddMonoidHom.mem_ker]
  change symbol (K := K) (V := V) d (derivative (K := K) (V := V) (v : V) f) = 0 ↔ _
  exact derivative_symbol_zero_iff (K := K) (V := V) d f (v : V)

#print axioms degreeSpace_mono
#print axioms shift_mem
#print axioms derivative_zero
#print axioms derivative_neg
#print axioms candidates
#print axioms candidateSymbol
#print axioms mem_nextCandidates

end UCFH.ActualFiltration
