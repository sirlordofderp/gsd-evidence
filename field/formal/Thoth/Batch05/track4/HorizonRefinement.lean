import Lean

namespace CSC05.Refinement

def path (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: rest => path step (step s a) rest

/-- Equality of depth-k refinement signatures, before any algorithm assigns class IDs. -/
def refines (step : S → A → S) (out : S → O) : Nat → S → S → Prop
  | 0, s, t => out s = out t
  | k+1, s, t => out s = out t ∧ ∀ a, refines step out k (step s a) (step t a)

def agrees (step : S → A → S) (out : S → O) (s t : S) :=
  ∀ w : List A, out (path step s w) = out (path step t w)

theorem depth_iff (step : S → A → S) (out : S → O) (k : Nat) (s t : S) :
    refines step out k s t ↔
    ∀ w : List A, w.length ≤ k → out (path step s w) = out (path step t w) := by
  induction k generalizing s t with
  | zero =>
    constructor
    · intro h w hn
      cases w with
      | nil => exact h
      | cons a w => simp at hn
    · intro h; exact h [] (Nat.le_refl 0)
  | succ k ih =>
    constructor
    · rintro ⟨eqout, hs⟩ w hn
      cases w with
      | nil => exact eqout
      | cons a w => exact (ih _ _).mp (hs a) w (Nat.le_of_succ_le_succ hn)
    · intro h
      exact ⟨h [] (Nat.zero_le _), fun a => (ih _ _).mpr (fun w hw =>
        h (a :: w) (Nat.succ_le_succ hw))⟩

theorem closed_pairs_sound (step : S → A → S) (out : S → O) (R : S → S → Prop)
    (obs : ∀ s t, R s t → out s = out t)
    (closed : ∀ s t, R s t → ∀ a, R (step s a) (step t a))
    {s t : S} (hr : R s t) : agrees step out s t := by
  intro w
  induction w generalizing s t with
  | nil => exact obs _ _ hr
  | cons a _w ih => exact ih (closed _ _ hr a)

theorem agreement_closed (step : S → A → S) (out : S → O) (s t : S)
    (h : agrees step out s t) :
    out s = out t ∧ ∀ a, agrees step out (step s a) (step t a) :=
  ⟨h [], fun a w => h (a :: w)⟩

theorem stable_iff_all_words (step : S → A → S) (out : S → O) (k : Nat)
    (stable : ∀ s t, refines step out k s t → refines step out (k+1) s t)
    (s t : S) : refines step out k s t ↔ agrees step out s t := by
  constructor
  · intro h
    exact closed_pairs_sound step out (refines step out k)
      (fun x y r => (stable x y r).1) (fun x y r => (stable x y r).2) h
  · intro h
    exact (depth_iff step out k s t).mpr (fun w _ => h w)

end CSC05.Refinement
