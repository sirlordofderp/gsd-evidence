import MathlibANFChart
import MathlibANFProduct

namespace UCFH.ANFChartReverse

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFMonomials UCFH.AffineFactors
open UCFH.ANFChart UCFH.ANFProduct
set_option maxHeartbeats 1000000

def emptyMask : (n : Nat) → Cube n
  | 0 => ()
  | n + 1 => (false, emptyMask n)

theorem empty_weight (n : Nat) : weight n (emptyMask n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem empty_monomial (n : Nat) (x : Cube n) : monomial n (emptyMask n) x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a, x⟩
    exact ih x

def liftFunction (n : Nat) : (Cube n → ZMod 2) →ₗ[ZMod 2] (Cube (n+1) → ZMod 2) where
  toFun g := fun x => g x.2
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem liftSpan (n d : Nat) (g : Cube n → ZMod 2) (hg : g ∈ squarefreeSpan n d) :
    liftFunction n g ∈ squarefreeSpan (n+1) d := by
  have hle : squarefreeSpan n d ≤ (squarefreeSpan (n+1) d).comap (liftFunction n) := by
    change Submodule.span (ZMod 2)
      {f : Cube n → ZMod 2 | ∃ m : Cube n, weight n m ≤ d ∧ f = monomial n m} ≤ _
    refine Submodule.span_le.2 ?_
    intro f hf
    rcases hf with ⟨m, hm, rfl⟩
    change liftFunction n (monomial n m) ∈ squarefreeSpan (n+1) d
    apply Submodule.subset_span
    refine ⟨(false, m), hm, ?_⟩
    funext x
    rcases x with ⟨a, x⟩
    rfl
  exact hle hg

def tailLift (n : Nat) : Vec n →ₗ[ZMod 2] Vec (n+1) where
  toFun x := Fin.cases (motive := fun _ => ZMod 2) 0 x
  map_add' := by
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Fin.cases (motive := fun _ => ZMod 2) 0 (x + y) 0 = Fin.cases (motive := fun _ => ZMod 2) 0 x 0 + Fin.cases (motive := fun _ => ZMod 2) 0 y 0
      simp
    · rfl
  map_smul' := by
    intro a x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Fin.cases (motive := fun _ => ZMod 2) 0 (a • x) 0 = a * Fin.cases (motive := fun _ => ZMod 2) 0 x 0
      simp
    · rfl

def headVector (n : Nat) : Vec (n+1) :=
  Fin.cases (motive := fun _ => ZMod 2) 1 (fun _ : Fin n => 0)

theorem chart_false (n : Nat) (x : Cube n) :
    chart (n+1) (false, x) = tailLift n (chart n x) := by
  change Fin.cases (motive := fun _ => ZMod 2) (if false then 1 else 0) (chart n x) = Fin.cases (motive := fun _ => ZMod 2) 0 (chart n x)
  simp

theorem chart_true (n : Nat) (x : Cube n) :
    chart (n+1) (true, x) = headVector n + tailLift n (chart n x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Fin.cases (motive := fun _ => ZMod 2) 1 (chart n x) 0 =
      Fin.cases (motive := fun _ => ZMod 2) 1 (fun _ : Fin n => (0 : ZMod 2)) 0 + Fin.cases (motive := fun _ => ZMod 2) 0 (chart n x) 0
    simp
  · change Fin.cases (motive := fun _ => ZMod 2) 1 (chart n x) j.succ =
      Fin.cases (motive := fun _ => ZMod 2) 1 (fun _ : Fin n => (0 : ZMod 2)) j.succ + Fin.cases (motive := fun _ => ZMod 2) 0 (chart n x) j.succ
    simp

def tailFactor (n : Nat) (a : Factor (ZMod 2) (Vec (n+1))) :
    Factor (ZMod 2) (Vec n) :=
  ⟨a.lin.comp (tailLift n), a.bias⟩

theorem affine_chart_mem (n : Nat) (a : Factor (ZMod 2) (Vec n)) :
    restrictChart n (value a) ∈ squarefreeSpan n 1 := by
  induction n with
  | zero =>
    have hm : monomial 0 (emptyMask 0) ∈ squarefreeSpan 0 1 :=
      Submodule.subset_span ⟨emptyMask 0, by decide, rfl⟩
    have he : restrictChart 0 (value a) =
        (value a (chart 0 ())) • monomial 0 (emptyMask 0) := by
      funext x
      cases x
      change value a (chart 0 ()) = value a (chart 0 ()) * 1
      rw [mul_one]
    rw [he]
    exact (squarefreeSpan 0 1).smul_mem _ hm
  | succ n ih =>
    have ht := liftSpan n 1 _ (ih (tailFactor n a))
    have hm : monomial (n+1) (true, emptyMask n) ∈ squarefreeSpan (n+1) 1 := by
      apply Submodule.subset_span
      refine ⟨(true, emptyMask n), ?_, rfl⟩
      change weight n (emptyMask n) + 1 ≤ 1
      rw [empty_weight]
    have he : restrictChart (n+1) (value a) =
        liftFunction n (restrictChart n (value (tailFactor n a))) +
          (a.lin (headVector n)) • monomial (n+1) (true, emptyMask n) := by
      funext x
      rcases x with ⟨b, x⟩
      change value a (chart (n+1) (b,x)) =
        value (tailFactor n a) (chart n x) +
          a.lin (headVector n) * monomial (n+1) (true, emptyMask n) (b,x)
      cases b with
      | false =>
        rw [chart_false]
        simp [monomial, value, tailFactor, LinearMap.comp_apply]
      | true =>
        rw [chart_true]
        simp only [monomial, empty_monomial, mul_one, value, tailFactor,
          LinearMap.comp_apply, map_add]
        ring
    rw [he]
    exact (squarefreeSpan (n+1) 1).add_mem ht
      ((squarefreeSpan (n+1) 1).smul_mem _ hm)

theorem squarefreeSpan_mono (n a b : Nat) (h : a ≤ b) :
    squarefreeSpan n a ≤ squarefreeSpan n b := by
  change Submodule.span (ZMod 2)
    {g : Cube n → ZMod 2 | ∃ m : Cube n, weight n m ≤ a ∧ g = monomial n m} ≤ _
  refine Submodule.span_le.2 ?_
  intro g hg
  rcases hg with ⟨m, hm, rfl⟩
  exact Submodule.subset_span ⟨m, hm.trans h, rfl⟩

theorem product_chart_mem (n : Nat) (xs : List (Factor (ZMod 2) (Vec n))) :
    restrictChart n (evalProduct xs) ∈ squarefreeSpan n xs.length := by
  induction xs with
  | nil =>
    have he : restrictChart n (evalProduct ([] : List (Factor (ZMod 2) (Vec n)))) =
        monomial n (emptyMask n) := by
      funext x
      change (1 : ZMod 2) = monomial n (emptyMask n) x
      exact (empty_monomial n x).symm
    rw [he]
    exact Submodule.subset_span ⟨emptyMask n, by rw [empty_weight]; exact Nat.zero_le _, rfl⟩
  | cons a xs ih =>
    have hm := squarefreeSpan_mul n 1 xs.length _ _ (affine_chart_mem n a) ih
    have he : restrictChart n (evalProduct (a :: xs)) =
        restrictChart n (value a) * restrictChart n (evalProduct xs) := by
      funext x
      change evalProduct (a :: xs) (chart n x) =
        value a (chart n x) * evalProduct xs (chart n x)
      simp only [evalProduct, List.map_cons, List.prod_cons]
    rw [he]
    simpa [Nat.add_comm, Nat.succ_eq_add_one] using hm

theorem chart_degree_le_squarefreeSpan (n d : Nat) :
    (degreeSpace (K := ZMod 2) (V := Vec n) d).map (restrictChart n) ≤
      squarefreeSpan n d := by
  have hle : degreeSpace (K := ZMod 2) (V := Vec n) d ≤
      (squarefreeSpan n d).comap (restrictChart n) := by
    change Submodule.span (ZMod 2)
      {g : Vec n → ZMod 2 | ∃ xs : List (Factor (ZMod 2) (Vec n)),
        xs.length ≤ d ∧ g = evalProduct xs} ≤ _
    refine Submodule.span_le.2 ?_
    intro g hg
    rcases hg with ⟨xs, hx, rfl⟩
    exact squarefreeSpan_mono n _ _ hx (product_chart_mem n xs)
  intro g hg
  rcases Submodule.mem_map.mp hg with ⟨f, hf, rfl⟩
  exact hle hf

theorem chart_degree_eq_squarefreeSpan (n d : Nat) :
    (degreeSpace (K := ZMod 2) (V := Vec n) d).map (restrictChart n) =
      squarefreeSpan n d :=
  le_antisymm (chart_degree_le_squarefreeSpan n d) (squarefreeSpan_le_chart_degree n d)

#print axioms affine_chart_mem
#print axioms product_chart_mem
#print axioms chart_degree_le_squarefreeSpan
#print axioms chart_degree_eq_squarefreeSpan

end UCFH.ANFChartReverse
