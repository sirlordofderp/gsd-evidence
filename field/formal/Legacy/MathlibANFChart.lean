import MathlibANFMonomials
import MathlibAffineFactors

namespace UCFH.ANFChart

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFMonomials UCFH.AffineFactors
set_option maxHeartbeats 1000000

abbrev Vec (n : Nat) := Fin n → ZMod 2

def chart : (n : Nat) → Cube n → Vec n
  | 0, _ => Fin.elim0
  | n + 1, (b, xs) => Fin.cases (if b then 1 else 0) (chart n xs)

def selected : (n : Nat) → Cube n → List (Fin n)
  | 0, _ => []
  | n + 1, (false, m) => (selected n m).map Fin.succ
  | n + 1, (true, m) => 0 :: (selected n m).map Fin.succ

theorem selected_length (n : Nat) (m : Cube n) :
    (selected n m).length = weight n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases m with ⟨b, m⟩
    cases b <;> simp [selected, weight, ih m]

def readCoords {n : Nat} : List (Fin n) → Vec n → ZMod 2
  | [], _ => 1
  | i :: is, x => x i * readCoords is x

theorem readCoords_succ {n : Nat} (is : List (Fin n)) (b : ZMod 2) (x : Vec n) :
    readCoords (is.map Fin.succ) (Fin.cases b x) = readCoords is x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, readCoords, Fin.cases_succ, ih]

theorem monomial_coordinates (n : Nat) (m x : Cube n) :
    monomial n m x = readCoords (selected n m) (chart n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases m with ⟨b, m⟩
    rcases x with ⟨a, x⟩
    cases b <;> cases a <;>
      simp [monomial, selected, chart, readCoords, readCoords_succ, ih m x]

def coordinateFactor {n : Nat} (i : Fin n) : Factor (ZMod 2) (Vec n) where
  lin := {
    toFun := fun x => x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  bias := 0

theorem eval_coordinate_factors {n : Nat} (is : List (Fin n)) (x : Vec n) :
    evalProduct (is.map coordinateFactor) x = readCoords is x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [evalProduct, List.map_cons, List.prod_cons, readCoords] at ih ⊢
    rw [ih]
    simp [value, coordinateFactor]

def restrictChart (n : Nat) : (Vec n → ZMod 2) →ₗ[ZMod 2] (Cube n → ZMod 2) where
  toFun f := fun x => f (chart n x)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem monomial_mem_chart_degree (n d : Nat) (m : Cube n) (h : weight n m ≤ d) :
    monomial n m ∈
      (degreeSpace (K := ZMod 2) (V := Vec n) d).map (restrictChart n) := by
  refine Submodule.mem_map.2 ?_
  refine ⟨evalProduct ((selected n m).map coordinateFactor), ?_, ?_⟩
  · apply Submodule.subset_span
    refine ⟨(selected n m).map coordinateFactor, ?_, rfl⟩
    simpa only [List.length_map, selected_length] using h
  · funext x
    change evalProduct ((selected n m).map coordinateFactor) (chart n x) =
      monomial n m x
    rw [eval_coordinate_factors, monomial_coordinates]

theorem squarefreeSpan_le_chart_degree (n d : Nat) :
    squarefreeSpan n d ≤
      (degreeSpace (K := ZMod 2) (V := Vec n) d).map (restrictChart n) := by
  change Submodule.span (ZMod 2)
    {g : Cube n → ZMod 2 | ∃ m : Cube n, weight n m ≤ d ∧ g = monomial n m} ≤ _
  refine Submodule.span_le.2 ?_
  intro g hg
  rcases hg with ⟨m, h, rfl⟩
  exact monomial_mem_chart_degree n d m h

#print axioms selected_length
#print axioms readCoords_succ
#print axioms monomial_coordinates
#print axioms eval_coordinate_factors
#print axioms monomial_mem_chart_degree
#print axioms squarefreeSpan_le_chart_degree

end UCFH.ANFChart
