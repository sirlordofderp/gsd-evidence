import Lean
namespace GSD.C64R
universe u v z
variable {X : Type u} {A : Type v} {Y : Type z}

def run (s : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => run s w (s a x)

def EqTrace (s : A → X → X) (f : X → Y) (x y : X) : Prop :=
  ∀ w : List A, f (run s w x) = f (run s w y)

def EqDepth (s : A → X → X) (f : X → Y) (k : Nat) (x y : X) : Prop :=
  ∀ w : List A, w.length ≤ k → f (run s w x) = f (run s w y)

def FiberOK (s : A → X → X) (f : X → Y) : Prop :=
  ∀ x y, (∀ a, s a x = s a y) → f x = f y → x = y

structure Ranking (s : A → X → X) (h : X → Nat) : Prop where
  stays : ∀ a x, h x = 0 → h (s a x) = 0
  drops : ∀ a x, h x ≠ 0 → h (s a x) < h x

theorem trace_separation_iff (s : A → X → X) (f : X → Y) (h : X → Nat)
    (r : Ranking s h) :
    (∀ x y, EqTrace s f x y → x = y) ↔
    (∀ x y, h x = 0 → h y = 0 → EqTrace s f x y → x = y) ∧ FiberOK s f := by
  constructor
  · intro sep
    constructor
    · intro x y _ _ e
      exact sep x y e
    · intro x y same mark
      apply sep x y
      intro w
      cases w with
      | nil => exact mark
      | cons a w => simp only [run, same a]
  · rintro ⟨core, fibers⟩
    have loop : ∀ n x y, h x ≤ n → h y ≤ n → EqTrace s f x y → x = y := by
      intro n
      induction n with
      | zero =>
        intro x y hx hy eqv
        exact core x y (by omega) (by omega) eqv
      | succ n ih =>
        intro x y hx hy eqv
        have step (a : A) (z : X) (hz : h z ≤ n+1) : h (s a z) ≤ n := by
          by_cases z0 : h z = 0
          · rw [r.stays a z z0]; omega
          · have lt := r.drops a z z0; omega
        apply fibers x y
        · intro a
          exact ih _ _ (step a x hx) (step a y hy) (fun w => eqv (a :: w))
        · exact eqv []
    intro x y
    exact loop (h x + h y) x y (by omega) (by omega)

theorem bounded_separation (s : A → X → X) (f : X → Y) (h : X → Nat)
    (r : Ranking s h) (D : Nat)
    (core : ∀ x y, h x = 0 → h y = 0 → EqDepth s f D x y → x = y)
    (fibers : FiberOK s f) : ∀ n x y,
    h x ≤ n → h y ≤ n → EqDepth s f (n+D) x y → x = y := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy e
    exact core x y (by omega) (by omega) (by simpa using e)
  | succ n ih =>
    intro x y hx hy eqv
    have step (a : A) (z : X) (hz : h z ≤ n+1) : h (s a z) ≤ n := by
      by_cases z0 : h z = 0
      · rw [r.stays a z z0]; omega
      · have lt := r.drops a z z0; omega
    apply fibers x y
    · intro a
      apply ih _ _ (step a x hx) (step a y hy)
      intro w hw
      exact eqv (a :: w) (by simp only [List.length_cons]; omega)
    · exact eqv [] (by simp)

theorem unique_successor_match (s : A → X → X) (f : X → Y) (L : Nat)
    (sep : ∀ x y, EqDepth s f L x y → x = y) (a : A) (x : X) :
    ∃ y, (∀ w : List A, w.length ≤ L →
      f (run s w y) = f (run s (a :: w) x)) ∧
    ∀ z, (∀ w : List A, w.length ≤ L →
      f (run s w z) = f (run s (a :: w) x)) → z = y := by
  exact ⟨s a x, fun _ _ => rfl, fun z eqv => sep z (s a x) eqv⟩

def idReset (sink : X) (a : Bool) (x : X) : X := if a then x else sink

theorem idReset_reachable_jointInj (sink : X) :
    (∀ x, run (idReset sink) [false] x = sink) ∧
    (∀ x y, (∀ a, idReset sink a x = idReset sink a y) → x = y) := by
  exact ⟨fun _ => rfl, fun _ _ h => h true⟩

theorem idReset_trace_iff_mark (sink : X) (f : X → Y) (x y : X) :
    EqTrace (idReset sink) f x y ↔ f x = f y := by
  constructor
  · intro e; exact e []
  · intro h w
    induction w generalizing x y with
    | nil => exact h
    | cons a w ih =>
      cases a with
      | false => exact rfl
      | true => exact ih x y h

end GSD.C64R
