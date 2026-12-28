import Mathlib.LinearAlgebra.FiniteDimensional

open scoped BigOperators

namespace UCFH.MomentRouting

variable {X B : Type*} [Fintype B] [DecidableEq B]

def mass (s : Finset X) (w : X → ℕ) (tag : X → B) (t : B) : ℕ :=
  ∑ x in s, if tag x = t then w x else 0

def joint (s : Finset X) (w : X → ℕ) (tag : X → B)
    (atom : X → Bool) (t : B) : ℕ :=
  ∑ x in s, if tag x = t ∧ atom x = true then w x else 0

def nextAtom (tag : X → B) (atom : X → Bool) (forced : B → Bool) (x : X) : Bool :=
  forced (tag x) || atom x

theorem route_joint (s : Finset X) (w : X → ℕ) (tag : X → B)
    (atom : X → Bool) (route : B → B) (forced : B → Bool) (target : B) :
    joint s w (fun x => route (tag x)) (nextAtom tag atom forced) target =
      ∑ t : B, if route t = target then
        (if forced t = true then mass s w tag t else joint s w tag atom t) else 0 := by
  classical
  let cell : X → B → ℕ := fun x t =>
    if tag x = t then
      if route t = target ∧ (forced t || atom x) = true then w x else 0
    else 0
  have single (x : X) :
      (∑ t : B, cell x t) = cell x (tag x) := by
    apply Finset.sum_eq_single (tag x)
    · intro b _hb hne
      simp [cell, Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have column (t : B) :
      (∑ x in s, cell x t) =
        if route t = target then
          (if forced t = true then mass s w tag t else joint s w tag atom t) else 0 := by
    by_cases hr : route t = target
    · cases hf : forced t <;> simp [hr, hf, cell, mass, joint]
      apply Finset.sum_congr rfl
      intro x _hx
      by_cases he : tag x = t <;> simp [he]
    · simp [hr, cell]
  calc
    joint s w (fun x => route (tag x)) (nextAtom tag atom forced) target =
      ∑ x in s, cell x (tag x) := by simp [joint, nextAtom, cell]
    _ = ∑ x in s, ∑ t : B, cell x t := by
      apply Finset.sum_congr rfl
      intro x _hx
      exact (single x).symm
    _ = ∑ t : B, ∑ x in s, cell x t := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact column t

theorem route_mass (s : Finset X) (w : X → ℕ) (tag : X → B)
    (route : B → B) (target : B) :
    mass s w (fun x => route (tag x)) target =
      ∑ t : B, if route t = target then mass s w tag t else 0 := by
  classical
  let cell : X → B → ℕ := fun x t =>
    if tag x = t then if route t = target then w x else 0 else 0
  have single (x : X) :
      (∑ t : B, cell x t) = cell x (tag x) := by
    apply Finset.sum_eq_single (tag x)
    · intro b _hb hne
      simp [cell, Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have column (t : B) :
      (∑ x in s, cell x t) = if route t = target then mass s w tag t else 0 := by
    by_cases hr : route t = target <;> simp [hr, cell, mass]
  calc
    mass s w (fun x => route (tag x)) target =
      ∑ x in s, cell x (tag x) := by simp [mass, cell]
    _ = ∑ x in s, ∑ t : B, cell x t := by
      apply Finset.sum_congr rfl
      intro x _hx
      exact (single x).symm
    _ = ∑ t : B, ∑ x in s, cell x t := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact column t

#print axioms route_mass

#print axioms route_joint

end UCFH.MomentRouting
