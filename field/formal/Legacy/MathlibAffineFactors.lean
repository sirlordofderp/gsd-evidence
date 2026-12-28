import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic.Ring

namespace UCFH.AffineFactors

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Factor (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  lin : V →ₗ[K] K
  bias : K

def value (a : Factor K V) (x : V) : K := a.lin x + a.bias

def translate (v : V) (a : Factor K V) : Factor K V :=
  ⟨a.lin, a.lin v + a.bias⟩

theorem value_translate (v : V) (a : Factor K V) (x : V) :
    value (translate v a) x = value a (x + v) := by
  simp only [value, translate, map_add, add_assoc]

theorem factor_increment (v : V) (a : Factor K V) (x : V) :
    value a (x + v) - value a x = a.lin v := by
  simp only [value, map_add]
  ring

def evalProduct (xs : List (Factor K V)) (x : V) : K :=
  (xs.map (fun a => value a x)).prod

def terms (v : V) : List (Factor K V) → List (K × List (Factor K V))
  | [] => []
  | a :: xs =>
    (a.lin v, xs.map (translate v)) ::
      (terms v xs).map (fun q => (q.1, a :: q.2))

def evalTerms (ts : List (K × List (Factor K V))) (x : V) : K :=
  (ts.map (fun q => q.1 * evalProduct q.2 x)).sum

theorem eval_translated_product (v x : V) (xs : List (Factor K V)) :
    evalProduct (xs.map (translate v)) x = evalProduct xs (x + v) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [evalProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [value_translate, ih]

theorem eval_prefixed (a : Factor K V) (ts : List (K × List (Factor K V))) (x : V) :
    evalTerms (ts.map (fun q => (q.1, a :: q.2))) x =
      value a x * evalTerms ts x := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih =>
    simp only [evalTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [evalProduct, List.map_cons, List.prod_cons]
    ring

theorem product_increment (v x : V) (xs : List (Factor K V)) :
    evalProduct xs (x + v) - evalProduct xs x = evalTerms (terms v xs) x := by
  induction xs with
  | nil => simp [evalProduct, terms, evalTerms]
  | cons a xs ih =>
    have hp := eval_prefixed a (terms v xs) x
    have ht := eval_translated_product v x xs
    have hv := factor_increment v a x
    simp only [terms, evalTerms, List.map_cons, List.sum_cons] at hp ih ⊢
    rw [hp, ht, ← ih]
    simp only [evalProduct, List.map_cons, List.prod_cons]
    rw [← hv]
    ring

theorem unmarked_length (v : V) (xs : List (Factor K V))
    (q : K × List (Factor K V)) (h : q ∈ terms v xs) :
    q.2.length + 1 = xs.length := by
  induction xs generalizing q with
  | nil => simp [terms] at h
  | cons a xs ih =>
    change q ∈ (a.lin v, xs.map (translate v)) ::
      (terms v xs).map (fun t => (t.1, a :: t.2)) at h
    rcases List.mem_cons.mp h with he | hm
    · subst q
      simp
    · rcases List.mem_map.mp hm with ⟨t, ht, he⟩
      subst q
      have hh := ih t ht
      change (t.2.length + 1) + 1 = xs.length + 1
      rw [hh]

def degreeSpace (d : ℕ) : Submodule K (V → K) :=
  Submodule.span K {g | ∃ xs : List (Factor K V), xs.length ≤ d ∧ g = evalProduct xs}

theorem evalTerms_mem (d : ℕ) (ts : List (K × List (Factor K V)))
    (h : ∀ q ∈ ts, q.2.length ≤ d) : evalTerms ts ∈ degreeSpace d := by
  induction ts with
  | nil =>
    have hz : (evalTerms ([] : List (K × List (Factor K V))) : V → K) = 0 := by
      funext x
      simp [evalTerms]
    rw [hz]
    exact Submodule.zero_mem _
  | cons q ts ih =>
    have hg : evalProduct q.2 ∈ degreeSpace d :=
      Submodule.subset_span ⟨q.2, h q (List.mem_cons_self _ _), rfl⟩
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have he : evalTerms (q :: ts) = q.1 • evalProduct q.2 + evalTerms ts := by
      funext x
      change evalTerms (q :: ts) x = q.1 * evalProduct q.2 x + evalTerms ts x
      simp only [evalTerms, List.map_cons, List.sum_cons]
    rw [he]
    exact (degreeSpace d).add_mem ((degreeSpace d).smul_mem _ hg) ht

theorem product_delta_mem (d : ℕ) (v : V) (xs : List (Factor K V))
    (hlen : xs.length ≤ d + 1) :
    (fun x => evalProduct xs (x + v) - evalProduct xs x) ∈ degreeSpace d := by
  have he : (fun x => evalProduct xs (x + v) - evalProduct xs x) =
      evalTerms (terms v xs) := by
    funext x
    exact product_increment v x xs
  rw [he]
  apply evalTerms_mem
  intro q hq
  apply Nat.le_of_succ_le_succ
  change q.2.length + 1 ≤ d + 1
  rw [unmarked_length v xs q hq]
  exact hlen

def derivative (v : V) : (V → K) →ₗ[K] (V → K) where
  toFun g := fun x => g (x + v) - g x
  map_add' := by
    intro f g
    funext x
    change f (x + v) + g (x + v) - (f x + g x) =
      (f (x + v) - f x) + (g (x + v) - g x)
    ring
  map_smul' := by
    intro a f
    funext x
    change a * f (x + v) - a * f x = a * (f (x + v) - f x)
    ring

theorem derivative_mem (d : ℕ) (v : V) (f : V → K)
    (hf : f ∈ degreeSpace (d + 1)) : derivative v f ∈ degreeSpace d := by
  have hle : degreeSpace (d + 1) ≤ (degreeSpace d).comap (derivative v) := by
    change Submodule.span K
      {g : V → K | ∃ xs : List (Factor K V), xs.length ≤ d + 1 ∧ g = evalProduct xs} ≤
      (degreeSpace d).comap (derivative v)
    refine Submodule.span_le.2 ?_
    intro g hg
    rcases hg with ⟨xs, hlen, rfl⟩
    change (fun x => evalProduct xs (x + v) - evalProduct xs x) ∈ degreeSpace d
    exact product_delta_mem d v xs hlen
  exact hle hf

#print axioms value_translate
#print axioms factor_increment
#print axioms product_increment
#print axioms unmarked_length
#print axioms product_delta_mem
#print axioms derivative_mem

end UCFH.AffineFactors
