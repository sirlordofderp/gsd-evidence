import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

namespace UCFH.FiberComposition

open BigOperators

variable {F M C : Type*}

abbrev Fiber (f : F → M) (m : M) := {x : F // f x = m}

def compositionFiberEquiv (fine : F → M) (coarse : M → C) (c : C) :
    Fiber (coarse ∘ fine) c ≃ (Σ m : Fiber coarse c, Fiber fine m.val) where
  toFun x := ⟨⟨fine x.val, x.property⟩, ⟨x.val,rfl⟩⟩
  invFun t := ⟨t.2.val, by
    change coarse (fine t.2.val) = c
    rw [t.2.property]
    exact t.1.property⟩
  left_inv x := Subtype.ext rfl
  right_inv t := by
    rcases t with ⟨⟨m,hm⟩,⟨x,hx⟩⟩
    change fine x = m at hx
    subst m
    rfl

theorem card_composition_fiber (fine : F → M) (coarse : M → C) (c : C)
    [Fintype F] [Fintype M] [DecidableEq M] [DecidableEq C] :
    Fintype.card (Fiber (coarse ∘ fine) c) =
      ∑ m : Fiber coarse c, Fintype.card (Fiber fine m.val) := by
  rw [Fintype.card_congr (compositionFiberEquiv fine coarse c), Fintype.card_sigma]

theorem direct_bound_by_staged (fine : F → M) (coarse : M → C) (c : C)
    [Fintype F] [Fintype M] [DecidableEq M] [DecidableEq C] (u v : Nat)
    (hu : ∀ m, Fintype.card (Fiber fine m) ≤ u)
    (hv : Fintype.card (Fiber coarse c) ≤ v) :
    Fintype.card (Fiber (coarse ∘ fine) c) ≤ v * u := by
  rw [card_composition_fiber]
  calc
    (∑ m : Fiber coarse c, Fintype.card (Fiber fine m.val)) ≤
        ∑ _m : Fiber coarse c, u :=
      Finset.sum_le_sum (fun m _ => hu m.val)
    _ = Fintype.card (Fiber coarse c) * u := by simp
    _ ≤ v * u := Nat.mul_le_mul_right u hv

def sigmaFiberEquiv {B : C → Type*} (c : C) :
    Fiber (Sigma.fst : (Σ t : C, B t) → C) c ≃ B c where
  toFun x := x.property ▸ x.val.2
  invFun y := ⟨⟨c,y⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨t,y⟩,h⟩
    change t = c at h
    subst t
    rfl
  right_inv y := rfl

#print axioms compositionFiberEquiv
#print axioms card_composition_fiber
#print axioms direct_bound_by_staged
#print axioms sigmaFiberEquiv

end UCFH.FiberComposition
