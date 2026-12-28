import Mathlib.Data.List.Basic

namespace GSD14.ObservationRefinement
variable {A X V : Type*} (step : A → X → X) (obs : X → V)
def run : List A → X → X
  | [], x => x
  | a :: w, x => run w (step a x)
def refine : Nat → X → X → Prop
  | 0, x, y => obs x = obs y
  | n+1, x, y => obs x = obs y ∧ ∀ a, refine n (step a x) (step a y)

theorem finite_horizon (n : Nat) (x y : X) : refine step obs n x y ↔
    ∀ w : List A, w.length ≤ n → obs (run step w x) = obs (run step w y) := by
  induction n generalizing x y with
  | zero =>
    constructor
    · intro h w hw; have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw); subst w; exact h
    · intro h; exact h [] (Nat.le_refl 0)
  | succ n ih =>
    constructor
    · rintro ⟨h0, hs⟩ (_|⟨a,w⟩) hw
      · exact h0
      · exact (ih _ _).1 (hs a) w (Nat.le_of_succ_le_succ hw)
    · intro h; constructor
      · exact h [] (Nat.zero_le _)
      · intro a; apply (ih _ _).2; intro w hw; exact h (a::w) (Nat.succ_le_succ hw)

theorem invariant_sound (R : X → X → Prop) (read : ∀ x y, R x y → obs x = obs y)
    (closed : ∀ x y, R x y → ∀ a, R (step a x) (step a y)) (n : Nat) (x y : X)
    (r : R x y) : refine step obs n x y := by
  induction n generalizing x y with
  | zero => exact read x y r
  | succ _ ih => exact ⟨read x y r, fun a => ih _ _ (closed x y r a)⟩

theorem all_stable (x y : X) (h : ∀ n, refine step obs n x y) (a : A) (n : Nat) :
    refine step obs n (step a x) (step a y) := (h (n+1)).2 a

end GSD14.ObservationRefinement
