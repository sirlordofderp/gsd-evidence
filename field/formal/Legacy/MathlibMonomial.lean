import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic.Ring

namespace UCFH.Monomial

variable {R : Type*} [CommRing R]

def shifted (xs : List (R × R)) : List R :=
  xs.map (fun q => q.1 + q.2)

def unshifted (xs : List (R × R)) : List R :=
  xs.map Prod.fst

-- One marked constant factor, followed by the remaining (unmarked) factors.
def markedTerms : List (R × R) → List (R × List R)
  | [] => []
  | (x, v) :: xs =>
    (v, shifted xs) :: (markedTerms xs).map (fun t => (t.1, x :: t.2))

def evalTerm (t : R × List R) : R :=
  t.1 * t.2.prod

def evalTerms (ts : List (R × List R)) : R :=
  (ts.map evalTerm).sum

theorem eval_prefix (x : R) (ts : List (R × List R)) :
    evalTerms (ts.map (fun t => (t.1, x :: t.2))) = x * evalTerms ts := by
  induction ts with
  | nil => simp [evalTerms]
  | cons t ts ih =>
    simp only [evalTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [evalTerm, List.prod_cons]
    ring

theorem product_difference (xs : List (R × R)) :
    (shifted xs).prod - (unshifted xs).prod = evalTerms (markedTerms xs) := by
  induction xs with
  | nil => simp [shifted, unshifted, markedTerms, evalTerms]
  | cons q xs ih =>
    rcases q with ⟨x, v⟩
    have pref := eval_prefix x (markedTerms xs)
    simp only [evalTerms] at pref
    simp only [shifted, unshifted, List.map_cons, List.prod_cons, markedTerms,
      evalTerms, List.sum_cons] at ih ⊢
    rw [pref, ← ih]
    simp only [evalTerm]
    ring

theorem marked_count (xs : List (R × R)) :
    (markedTerms xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rcases q with ⟨x, v⟩
    simp [markedTerms, ih]

theorem unmarked_length (xs : List (R × R)) (t : R × List R)
    (h : t ∈ markedTerms xs) : t.2.length + 1 = xs.length := by
  induction xs generalizing t with
  | nil => simp [markedTerms] at h
  | cons q xs ih =>
    rcases q with ⟨x, v⟩
    change t ∈ (v, shifted xs) ::
      (markedTerms xs).map (fun s => (s.1, x :: s.2)) at h
    rcases List.mem_cons.mp h with he | hm
    · subst t
      simp [shifted]
    · rcases List.mem_map.mp hm with ⟨s, hs, he⟩
      subst t
      have hh := ih s hs
      change (s.2.length + 1) + 1 = xs.length + 1
      rw [hh]

#print axioms eval_prefix
#print axioms product_difference
#print axioms marked_count
#print axioms unmarked_length

end UCFH.Monomial
