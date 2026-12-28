import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace GSD15.SharpFibres
open scoped BigOperators
variable {X Q I K : Type*} [Field K] [Fintype Q]

/-- A bank of sharp tests on labels, pulled back to the physical states. -/
def test (q : X → Q) (bank : I → Q → Bool) (i : I) : X → K :=
  fun x => if bank i (q x) then 1 else 0

def obs (q : X → Q) (bank : I → Q → Bool) : Subalgebra K (X → K) :=
  Algebra.adjoin K (Set.range (test (K := K) q bank))

theorem oriented (q : X → Q) (bank : I → Q → Bool) {a b : Q}
    (h : ∃ i, bank i a ≠ bank i b) :
    ∃ f ∈ obs (K := K) q bank,
      (∀ x, q x = a → f x = 1) ∧ (∀ x, q x = b → f x = 0) := by
  obtain ⟨i, hi⟩ := h
  have hm : test (K := K) q bank i ∈ obs (K := K) q bank :=
    Algebra.subset_adjoin ⟨i,rfl⟩
  cases ha : bank i a <;> cases hb : bank i b
  · exact (hi (ha.trans hb.symm)).elim
  · refine ⟨1 - test (K := K) q bank i, (obs (K := K) q bank).sub_mem (obs (K := K) q bank).one_mem hm, ?_, ?_⟩ <;>
      intro x hx <;> simp [test, hx, ha, hb]
  · refine ⟨test (K := K) q bank i, hm, ?_, ?_⟩ <;> intro x hx <;> simp [test, hx, ha, hb]
  · exact (hi (ha.trans hb.symm)).elim

theorem fibre_indicator (q : X → Q) (bank : I → Q → Bool)
    (sep : ∀ a b, a ≠ b → ∃ i, bank i a ≠ bank i b) (a : Q) [DecidableEq Q] :
    (fun x => if q x = a then (1 : K) else 0) ∈ obs (K := K) q bank := by
  classical
  have all : ∀ b : Q, ∃ f ∈ obs (K := K) q bank,
      (∀ x, q x = a → f x = 1) ∧ (a ≠ b → ∀ x, q x = b → f x = 0) := by
    intro b
    by_cases hab : a = b
    · exact ⟨1, (obs (K := K) q bank).one_mem, fun _ _ => rfl, fun n => (n hab).elim⟩
    obtain ⟨f,hf,h1,h0⟩ := oriented (K := K) q bank (sep a b hab)
    exact ⟨f,hf,h1,fun _ => h0⟩
  choose f hf h1 h0 using all
  have eq : (fun x => if q x = a then (1 : K) else 0) = ∏ b, f b := by
    funext x
    rw [Finset.prod_apply]
    by_cases hx : q x = a
    · simpa [hx] using (Finset.prod_eq_one (s := Finset.univ) (f := fun b => f b x) (fun b _ => h1 b x hx)).symm
    · simpa [hx] using (Finset.prod_eq_zero (f := fun b => f b x) (Finset.mem_univ (q x)) (h0 _ (Ne.symm hx) x rfl)).symm
  rw [eq]
  exact (obs (K := K) q bank).prod_mem (fun b _ => hf b)

theorem every_pullback (q : X → Q) (bank : I → Q → Bool)
    (sep : ∀ a b, a ≠ b → ∃ i, bank i a ≠ bank i b) (g : Q → K) :
    (fun x => g (q x)) ∈ obs (K := K) q bank := by
  classical
  let e (a : Q) : X → K := fun x => if q x = a then 1 else 0
  have eq : (fun x => g (q x)) = ∑ a, g a • e a := by
    funext x
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, mul_ite]
  rw [eq]
  exact (obs (K := K) q bank).sum_mem (fun a _ => (obs (K := K) q bank).smul_mem (fibre_indicator q bank sep a) (g a))

def factors (q : X → Q) : Subalgebra K (X → K) where
  carrier := {f | ∃ g : Q → K, ∀ x, f x = g (q x)}
  algebraMap_mem' c := ⟨fun _ => c, fun _ => rfl⟩
  mul_mem' := by rintro f g ⟨F,hF⟩ ⟨G,hG⟩; exact ⟨F*G, fun x => congrArg₂ (·*·) (hF x) (hG x)⟩
  add_mem' := by rintro f g ⟨F,hF⟩ ⟨G,hG⟩; exact ⟨F+G, fun x => congrArg₂ (·+·) (hF x) (hG x)⟩

theorem generated_eq_pullbacks (q : X → Q) (bank : I → Q → Bool)
    (sep : ∀ a b, a ≠ b → ∃ i, bank i a ≠ bank i b) : obs (K := K) q bank = factors q := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro f ⟨i,rfl⟩
    exact ⟨fun a => if bank i a then 1 else 0, fun _ => rfl⟩
  · rintro f ⟨g,hg⟩
    have h : f = (fun x => g (q x)) := funext hg
    rw [h]
    exact every_pullback q bank sep g

end GSD15.SharpFibres
