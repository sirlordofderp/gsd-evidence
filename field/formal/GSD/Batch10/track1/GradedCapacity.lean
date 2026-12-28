import Mathlib.Tactic

namespace GSD10.GradedCapacity

variable {P A B : Type*} [Fintype P] [Fintype A] [DecidableEq B]
def load (c : P → Nat) (u : A → P → B) (a : A) (b : B) :=
  ∑ p, if u a p = b then c p else 0
def next (c : P → Nat) (u : A → P → B) (b : B) :=
  Finset.univ.sup (fun a => load c u a b)

theorem sufficient (c : P → Nat) (u : A → P → B) (a : A) (b : B) :
    load c u a b ≤ next c u b := by
  unfold next
  exact Finset.le_sup (f := fun x => load c u x b) (Finset.mem_univ a)

theorem least (c : P → Nat) (u : A → P → B) (b : B) (v : Nat) :
    next c u b ≤ v ↔ ∀ a, load c u a b ≤ v := by simp [next, Finset.sup_le_iff]

theorem conditional_sum_floor [Fintype B] (c : P → Nat) (u : A → P → B) (slots : B → Nat)
    (h : ∀ a b, load c u a b ≤ slots b) :
    ∑ b, next c u b ≤ ∑ b, slots b := by
  apply Finset.sum_le_sum; intro b _
  exact (least c u b _).2 fun a => h a b

end GSD10.GradedCapacity
