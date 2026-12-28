import Mathlib.LinearAlgebra.Basic

/- Ω100 C52/G1. K a o is the supplied *joint* action/observation
   operator; no assumption of independent observations or resets is used. -/
namespace GSD.B24.JointTranscripts

variable {R V A O : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- A deterministic experiment may choose its next action from the observed outcome. -/
inductive Policy (A O : Type*) where
  | stop
  | ask (a : A) (next : O → Policy A O)

def word (K : A → O → V →ₗ[R] V) (unit : V) : List (A × O) → V
  | [] => unit
  | (a, o) :: w => K a o (word K unit w)

/-- Complete transcript weight (not the weight of a prematurely truncated prefix).
    When the tested path and the stopping time disagree, the complete event is empty. -/
def controlled (K : A → O → V →ₗ[R] V) (unit : V) : Policy A O → List O → V
  | .stop, [] => unit
  | .stop, _ :: _ => 0
  | .ask _ _, [] => 0
  | .ask a next, o :: os => K a o (controlled K unit (next o) os)

def route : Policy A O → List O → Option (List (A × O))
  | .stop, [] => some []
  | .stop, _ :: _ => none
  | .ask _ _, [] => none
  | .ask a next, o :: os => (route (next o) os).map (fun w => (a, o) :: w)

def schedule : List A → Policy A O
  | [] => .stop
  | a :: as => .ask a (fun _ => schedule as)

theorem controlled_from_word (K : A → O → V →ₗ[R] V) (unit : V)
    (p : Policy A O) (os : List O) :
    controlled K unit p os =
      match route p os with | none => 0 | some w => word K unit w := by
  induction os generalizing p with
  | nil => cases p <;> rfl
  | cons o os ih =>
    cases p with
    | stop => rfl
    | ask a next =>
      simp only [controlled, route, ih (next o)]
      cases route (next o) os with
      | none => exact map_zero _
      | some w => rfl

theorem fixed_schedule_word (K : A → O → V →ₗ[R] V) (unit : V)
    (w : List (A × O)) :
    controlled K unit (schedule (w.map Prod.fst)) (w.map Prod.snd) = word K unit w := by
  induction w with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨a, o⟩
    exact congrArg (K a o) ih

theorem word_iff_adaptive (K : A → O → V →ₗ[R] V) (unit : V)
    (L M : V →ₗ[R] R) :
    (∀ w, L (word K unit w) = M (word K unit w)) ↔
    ∀ p os, L (controlled K unit p os) = M (controlled K unit p os) := by
  constructor
  · intro h p os
    rw [controlled_from_word]
    cases route p os with
    | none => simp
    | some w => exact h w
  · intro h w
    simpa only [fixed_schedule_word] using h (schedule (w.map Prod.fst)) (w.map Prod.snd)

end GSD.B24.JointTranscripts
