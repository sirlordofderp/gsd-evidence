import MathlibANFChartReverse
import MathlibANFBijection
import MathlibANFReverse
import MathlibRecursiveFiltration

namespace UCFH.ANFConcreteFiltration

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFMonomials UCFH.ANFReverse
open UCFH.ANFChart UCFH.ANFChartReverse UCFH.ANFBijection
open UCFH.AffineFactors UCFH.RecursiveFiltration
set_option maxHeartbeats 1000000

def encode (n : Nat) (f : Vec n → ZMod 2) : Coeffs n :=
  compile n (restrictChart n f)

theorem degreeSpace_iff_encode (n d : Nat) (f : Vec n → ZMod 2) :
    f ∈ degreeSpace (K := ZMod 2) (V := Vec n) d ↔ DegreeBound n d (encode n f) := by
  have he : eval n (encode n f) = restrictChart n f :=
    funext (eval_compile n (restrictChart n f))
  rw [← squarefreeSpan_iff_degree n d (encode n f), he, ← chart_degree_eq_squarefreeSpan n d]
  constructor
  · intro hf
    exact Submodule.mem_map.mpr ⟨f, hf, rfl⟩
  · intro hf
    rcases Submodule.mem_map.mp hf with ⟨g, hg, heq⟩
    have hgf : g = f := restrictChart_injective n heq
    exact hgf ▸ hg

theorem mem_masks (n : Nat) (m : Cube n) : m ∈ masks n := by
  induction n with
  | zero =>
    cases m
    simp [masks]
  | succ n ih =>
    rcases m with ⟨b, m⟩
    simp only [masks, List.mem_append, List.mem_map]
    cases b with
    | false => exact Or.inl ⟨m, ih m, rfl⟩
    | true => exact Or.inr ⟨m, ih m, rfl⟩

theorem list_all_spec {X : Type*} (p : X → Bool) (l : List X) :
    l.all p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.all, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨ha, hl⟩ x (rfl | hx)
      · exact ha
      · exact hl x hx
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

def checkDegree (n d : Nat) (c : Coeffs n) : Bool :=
  (masks n).all fun m =>
    if d < weight n m then decide (coefficient n c m = 0) else true

theorem checkDegree_spec (n d : Nat) (c : Coeffs n) :
    checkDegree n d c = true ↔ DegreeBound n d c := by
  unfold checkDegree
  rw [list_all_spec]
  constructor
  · intro h m hm
    have hh := h m (mem_masks n m)
    simpa [hm] using hh
  · intro h m _
    by_cases hm : d < weight n m
    · simp [hm, h m hm]
    · simp [hm]

def concreteRun (n d : Nat) (f : Vec n → ZMod 2) (v : Vec n) : Bool :=
  let c := encode n (derivative v f)
  runChecks (fun j => checkDegree n j c) (decide (derivative v f 0 = 0)) d

theorem concreteLayer_spec (n j : Nat) (f : Vec n → ZMod 2) (v : Vec n) :
    checkDegree n j (encode n (derivative v f)) = true ↔ layerZero j f v :=
  (checkDegree_spec n j _).trans
    ((degreeSpace_iff_encode n j _).symm.trans (layerZero_iff j f v).symm)

theorem concreteRun_correct (n d : Nat) (f : Vec n → ZMod 2) (v : Vec n)
    (h : DegreeBound n (d + 2) (encode n f)) :
    concreteRun n d f v = true ↔ ∀ x, f (x + v) = f x := by
  unfold concreteRun
  exact runChecks_correct d f ((degreeSpace_iff_encode n (d + 2) f).mpr h) v
    (fun j => checkDegree n j (encode n (derivative v f)))
    (decide (derivative v f 0 = 0)) (fun j => concreteLayer_spec n j f v) (by simp)

#print axioms degreeSpace_iff_encode
#print axioms mem_masks
#print axioms checkDegree_spec
#print axioms concreteLayer_spec
#print axioms concreteRun_correct

end UCFH.ANFConcreteFiltration
