import MathlibANFConcreteFiltration
import MathlibActualFiltration

namespace UCFH.ANFTopSymbol

open UCFH.ANFChart UCFH.ANFDegree UCFH.BooleanANF UCFH.ANFReverse
open UCFH.ANFConcreteFiltration UCFH.AffineFactors UCFH.ActualFiltration UCFH.DegreeQuotient
set_option maxHeartbeats 1000000

abbrev TopMask (n d : Nat) := {m : Cube n // weight n m = d + 1}

def topAt (n d : Nat) (m : TopMask n d) : (Vec n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (extractLinear n m.val).comp (restrictChart n)

theorem topAt_eq_coefficient (n d : Nat) (m : TopMask n d) (g : Vec n → ZMod 2) :
    topAt n d m g = coefficient n (encode n g) m.val :=
  extract_eq_coefficient n m.val (restrictChart n g)

theorem topAt_lower_zero (n d : Nat) (m : TopMask n d) (g : Vec n → ZMod 2)
    (h : g ∈ degreeSpace d) :
    topAt n d m g = 0 := by
  rw [topAt_eq_coefficient]
  exact (degreeSpace_iff_encode n d g).mp h m.val (by rw [m.property]; exact Nat.lt_succ_self d)

theorem topAt_shift (n d : Nat) (m : TopMask n d) (v : Vec n) (g : Vec n → ZMod 2)
    (h : g ∈ degreeSpace (d+1)) :
    topAt n d m (shift v g) = topAt n d m g := by
  have hz := topAt_lower_zero n d m _ (shift_sub_mem d v g h)
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

def concreteTop (n d : Nat) (f : Vec n → ZMod 2) :
    candidates d f →+ (TopMask n d → ZMod 2) where
  toFun := fun v m => topAt n d m (derivative (v : Vec n) f)
  map_zero' := by
    funext m
    change topAt n d m (derivative (0 : Vec n) f) = 0
    rw [derivative_zero, map_zero]
  map_add' := by
    intro v w
    funext m
    change topAt n d m (derivative ((v : Vec n) + (w : Vec n)) f) =
      topAt n d m (derivative (v : Vec n) f) + topAt n d m (derivative (w : Vec n) f)
    rw [derivative_cocycle, map_add,
      topAt_shift n d m (v : Vec n) (derivative (w : Vec n) f) w.property]

theorem top_vanish_iff (n d : Nat) (g : Vec n → ZMod 2)
    (h : g ∈ degreeSpace (d+1)) :
    (∀ m : TopMask n d, topAt n d m g = 0) ↔ g ∈ degreeSpace d := by
  constructor
  · intro hz
    apply (degreeSpace_iff_encode n d g).mpr
    intro m hm
    by_cases hb : d + 1 < weight n m
    · exact (degreeSpace_iff_encode n (d+1) g).mp h m hb
    · have he : weight n m = d + 1 := by omega
      exact (topAt_eq_coefficient n d ⟨m, he⟩ g).symm.trans (hz ⟨m, he⟩)
  · intro hg m
    exact topAt_lower_zero n d m g hg

theorem concreteTop_ker (n d : Nat) (f : Vec n → ZMod 2) :
    (concreteTop n d f).ker = nextCandidates d f := by
  ext v
  rw [AddMonoidHom.mem_ker, mem_nextCandidates]
  constructor
  · intro h
    apply (top_vanish_iff n d _ v.property).mp
    intro m
    exact congrFun h m
  · intro h
    funext m
    exact (top_vanish_iff n d _ v.property).mpr h m

#print axioms topAt_eq_coefficient
#print axioms topAt_shift
#print axioms concreteTop
#print axioms top_vanish_iff
#print axioms concreteTop_ker

end UCFH.ANFTopSymbol
