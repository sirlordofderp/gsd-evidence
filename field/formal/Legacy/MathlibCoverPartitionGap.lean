import Mathlib.Logic.Function.Basic
import MathlibStableCover

namespace UCFH.CoverPartitionGap
open UCFH.StableCover

inductive Raw (I : Type) where
  | lo : Raw I
  | hi : Raw I
  | mid : I → Raw I

variable {I S : Type} [DecidableEq I]

def rotate (rot : I → I) : Raw I → Raw I
  | .lo => .hi
  | .hi => .lo
  | .mid i => .mid (rot i)

def reset (mark : I) : Raw I → Raw I
  | .lo => .lo
  | .hi => .lo
  | .mid i => if i = mark then .lo else .mid i

def pow (rot : I → I) : ℕ → Raw I → Raw I
  | 0, x => x
  | k+1, x => rotate rot (pow rot k x)

theorem canonical_injective (rot : I → I) (mark : I) (enc : Raw I → S)
    (sep : enc .lo ≠ enc .hi)
    (gr : ∀ x y, enc x = enc y → enc (rotate rot x) = enc (rotate rot y))
    (rr : ∀ x y, enc x = enc y → enc (reset mark x) = enc (reset mark y))
    (returns : ∀ i, ∃ k, pow rot k (.mid i) = .mid i ∧
      pow rot k .lo = .hi ∧ pow rot k .hi = .lo)
    (route : ∀ i j, i ≠ j → ∃ k t, pow rot k (.mid i) = .mid mark ∧
      pow rot k (.mid j) = .mid t ∧ t ≠ mark) : Function.Injective enc := by
  have iter (k : ℕ) {x y} (h : enc x = enc y) :
      enc (pow rot k x) = enc (pow rot k y) := by
    induction k with
    | zero => exact h
    | succ k ih => exact gr _ _ ih
  have notLo (i : I) : enc (.mid i) ≠ enc .lo := by
    intro h
    obtain ⟨k,hm,hl,_⟩ := returns i
    have he := iter k h
    rw [hm,hl] at he
    exact sep (h.symm.trans he)
  have notHi (i : I) : enc (.mid i) ≠ enc .hi := by
    intro h
    obtain ⟨k,hm,_,hh⟩ := returns i
    have he := iter k h
    rw [hm,hh] at he
    exact sep (he.symm.trans h)
  have notMerge (i j : I) (hne : i ≠ j) : enc (.mid i) ≠ enc (.mid j) := by
    intro h
    obtain ⟨k,t,hi,hj,ht⟩ := route i j hne
    have he := iter k h
    rw [hi,hj] at he
    have he' := rr _ _ he
    simp only [reset, if_pos rfl, if_neg ht] at he'
    exact notLo t he'.symm
  intro x y h
  cases x <;> cases y
  · rfl
  · exact False.elim (sep h)
  · exact False.elim (notLo _ h.symm)
  · exact False.elim (sep h.symm)
  · rfl
  · exact False.elim (notHi _ h.symm)
  · exact False.elim (notLo _ h)
  · exact False.elim (notHi _ h)
  · rename_i i j
    by_cases hij : i = j
    · subst j
      rfl
    · exact False.elim (notMerge _ _ hij h)

def action (rot : I → I) (mark : I) (x : Raw I) (which : Bool) : Raw I :=
  if which then rotate rot x else reset mark x

-- false/true replies denote 1/2 and 3/2, respectively.
def acceptable (x : Raw I) (_ : Unit) (b : Bool) : Prop :=
  match x with
  | .lo => b = false
  | .hi => b = true
  | .mid _ => True

theorem two_state_online (rot : I → I) (mark : I) :
    Realizable (action rot mark) (@acceptable I) Bool := by
  apply cover_to_machine
  refine ⟨fun b x => acceptable x () b, ?_, ?_, ?_⟩
  · intro x
    cases x
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
    · exact ⟨false,True.intro⟩
  · intro b q
    cases q
    exact ⟨b,fun _ h => h⟩
  · intro b a
    cases a
    · refine ⟨false,?_⟩
      intro x _
      cases x with
      | lo => rfl
      | hi => rfl
      | mid i => by_cases h : i = mark <;> simp [action,reset,acceptable,h]
    · refine ⟨!b,?_⟩
      intro x hx
      cases x <;> cases b <;> simp_all [action,rotate,acceptable]

#print axioms canonical_injective
#print axioms two_state_online

end UCFH.CoverPartitionGap
