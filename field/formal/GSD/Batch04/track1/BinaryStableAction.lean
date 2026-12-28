import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic

/- C74R-T1: character covariance of a binary record and vanishing correlation
   for a different character.  A Bool permutation is represented by its xor mask.
   An actual permutation action is assumed; the updater itself need not be invertible a priori. -/
namespace GSD.B04.StableBit
open scoped BigOperators

def flip (s b : Bool) : Bool := Bool.xor s b

theorem surjective_binary_update {X : Type} (f : X → Bool) (T : X → X) (u : Bool → Bool)
    (onto : Function.Surjective f) (motion : Function.Surjective T)
    (ok : ∀ x, f (T x) = u (f x)) : ∀ b, u b = flip (u false) b := by
  have hu : Function.Surjective u := by
    intro b
    obtain ⟨y,hy⟩ := onto b
    obtain ⟨x,hx⟩ := motion y
    exact ⟨f x,(ok x).symm.trans ((congrArg f hx).trans hy)⟩
  have distinct : u false ≠ u true := by
    intro eq
    obtain ⟨b,hb⟩ := hu (!(u false))
    have c : u false = !(u false) := by
      cases b with
      | false => exact hb
      | true => exact eq.trans hb
    cases h0 : u false <;> rw [h0] at c <;> contradiction
  intro b
  cases b <;> cases h0 : u false <;> cases h1 : u true <;>
    simp_all [flip,Bool.xor]

theorem updates_induce_character {G X : Type} [Group G] [MulAction G X]
    (f : X → Bool) (u : G → Bool → Bool) (onto : Function.Surjective f)
    (ok : ∀ g x, f (g • x) = u g (f x)) :
    (∀ g b, u g b = flip (u g false) b) ∧
    (∀ g h, u (g*h) false = flip (u g false) (u h false)) ∧ u 1 false = false := by
  have shape (g : G) := surjective_binary_update f (fun x => g • x) (u g)
    onto (fun x => ⟨g⁻¹ • x, by simp⟩) (ok g)
  obtain ⟨x,hx⟩ := onto false
  refine ⟨shape,?_,?_⟩
  · intro g h
    calc
      u (g*h) false = f ((g*h) • x) := by rw [ok,hx]
      _ = u g (u h false) := by rw [mul_smul,ok,ok,hx]
      _ = _ := shape _ _
  · simpa [hx] using (ok 1 x).symm

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem off_character_sum_zero {X : Type} [Fintype X] (t : Equiv.Perm X)
    (f z : X → Bool) (s a : Bool) (diff : s ≠ a)
    (hf : ∀ x, f (t x) = flip s (f x)) (hz : ∀ x, z (t x) = flip a (z x)) :
    ∑ x, sign (f x) * sign (z x) = 0 := by
  have neg (x : X) : sign (f (t x)) * sign (z (t x)) = -(sign (f x) * sign (z x)) := by
    rw [hf,hz]
    cases s <;> cases a <;> cases f x <;> cases z x <;> simp_all [flip,sign,Bool.xor]
  have h : (∑ x, sign (f x)*sign (z x)) = -(∑ x, sign (f x)*sign (z x)) := by
    calc
      _ = ∑ x, sign (f (t x))*sign (z (t x)) := (Equiv.sum_comp t (fun x => sign (f x)*sign (z x))).symm
      _ = ∑ x, -(sign (f x)*sign (z x)) := Finset.sum_congr rfl (fun x _ => neg x)
      _ = _ := Finset.sum_neg_distrib
  omega

#print axioms surjective_binary_update
#print axioms updates_induce_character
#print axioms off_character_sum_zero
end GSD.B04.StableBit
