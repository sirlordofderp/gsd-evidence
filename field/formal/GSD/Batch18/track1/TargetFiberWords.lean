import Mathlib.Data.Set.Image

namespace GSD18.TargetFiberWords

def run {A X : Type*} (step : A → X → X) (x : X) : List A → X
  | [] => x
  | a :: w => run step (step a x) w

variable {A X Q : Type*} (s : A → X → X) (t : A → Q → Q) (q : X → Q)
variable (hq : ∀ a x, q (s a x) = t a (q x))

theorem run_descends (w : List A) (x : X) : q (run s x w) = run t (q x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simpa only [run,hq] using ih (s a x)

theorem some_every_quotient (p z : Q) (hp : ∃ x, q x = p) (w : List A) :
    ((∃ x, q x = p ∧ q (run s x w) = z) ↔ run t p w = z) ∧
    ((∀ x, q x = p → q (run s x w) = z) ↔ run t p w = z) := by
  obtain ⟨x,hx⟩ := hp
  constructor
  · constructor
    · rintro ⟨y,hy,hh⟩
      simpa [run_descends s t q hq,hy] using hh
    · intro h; exact ⟨x,hx,by simpa [run_descends s t q hq,hx] using h⟩
  · constructor
    · intro h; simpa [run_descends s t q hq,hx] using h x hx
    · intro h y hy; simpa [run_descends s t q hq,hy] using h

theorem cost_sets_equal {C : Type*} (cost : List A → C) (x : X) (z : Q) :
    cost '' {w | q (run s x w) = z} = cost '' {w | run t (q x) w = z} := by
  simp only [run_descends s t q hq]

end GSD18.TargetFiberWords
