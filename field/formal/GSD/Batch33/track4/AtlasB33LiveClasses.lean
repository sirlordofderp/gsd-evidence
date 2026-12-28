import Init

/-! BRG-058, graph portion only. Vertices are *live* product states.
'E' lists possible live-to-live transitions; 'exit' means a possible
single transition to absorbing success. Paths below never pass through
success. No stochastic or quantitative statement is assumed or proved. -/
namespace GSD33.LiveClasses

variable {α : Type} {E : α → α → Prop}

/-- Finite, possibly empty, path consisting solely of live vertices. -/
inductive Reach (E : α → α → Prop) (x : α) : α → Prop where
  | stay : Reach E x x
  | next : Reach E x y → E y z → Reach E x z

theorem append_path {x y z : α} (h : Reach E x y) (k : Reach E y z) :
    Reach E x z := by
  induction k with
  | stay => exact h
  | next _ e ih => exact .next ih e

/-- A closed predicate contains every descendant of any of its vertices. -/
theorem stays_inside {C : α → Prop}
    (closed : ∀ a b, C a → E a b → C b) {x y : α}
    (hx : C x) (p : Reach E x y) : C y := by
  induction p with
  | stay => exact hx
  | next _ e ih => exact closed _ _ ih e

private theorem scan_sink (L : List α) (x : α) :
    ∃ z, Reach E x z ∧ ∀ y, y ∈ L → Reach E z y → Reach E y z := by
  induction L generalizing x with
  | nil => exact ⟨x, .stay, by intro y h; cases h⟩
  | cons y ys ih =>
    by_cases h : Reach E x y
    · obtain ⟨z, yz, rest⟩ := ih y
      refine ⟨z, append_path h yz, ?_⟩
      intro w hw zw
      cases hw with
      | head => exact yz
      | tail _ ht => exact rest w ht zw
    · obtain ⟨z, xz, rest⟩ := ih x
      refine ⟨z, xz, ?_⟩
      intro w hw zw
      cases hw with
      | head => exact False.elim (h (append_path xz zw))
      | tail _ ht => exact rest w ht zw

/-- There is a reachable bottom strongly connected component, using an
actual finite list covering the vertices, not a postulated terminal class. -/
theorem reachable_bottom (L : List α) (covers : ∀ x, x ∈ L) (x : α) :
    ∃ z, Reach E x z ∧ ∀ y, Reach E z y → Reach E y z := by
  obtain ⟨z, xz, hz⟩ := scan_sink (E := E) L x
  exact ⟨z, xz, fun y zy => hz y (covers y) zy⟩

def CanHit (E : α → α → Prop) (exit : α → Prop) (x : α) : Prop :=
  ∃ y, Reach E x y ∧ exit y

/-- A nonempty communicating class with neither an edge to success nor
a live-to-live edge out of the class. Closure makes communication internal. -/
def ClosedLive (E : α → α → Prop) (exit C : α → Prop) : Prop :=
  (∃ x, C x) ∧ (∀ x y, C x → C y → Reach E x y) ∧
  (∀ x y, C x → E x y → C y) ∧ ∀ x, C x → ¬exit x

def Accessible (E : α → α → Prop) (init : α → Prop) (x : α) : Prop :=
  ∃ i, init i ∧ Reach E i x

/-- This equivalence concerns reachability in the support graph only.
'init' can be the supported live states of an initial distribution.
It does not assert an almost-sure hit or bound any hitting time. -/
theorem reachable_trap_iff (L : List α) (covers : ∀ x, x ∈ L)
    (init exit : α → Prop) :
    (∃ C, ClosedLive E exit C ∧ ∃ x, Accessible E init x ∧ C x) ↔
    (∃ x, Accessible E init x ∧ ¬ CanHit E exit x) := by
  constructor
  · intro h
    obtain ⟨C, ⟨_, _, closed, noExit⟩, x, hx, xc⟩ := h
    refine ⟨x, hx, ?_⟩
    intro hit
    obtain ⟨y, xy, exits⟩ := hit
    exact noExit y (stays_inside closed xc xy) exits
  · intro h
    obtain ⟨x, ⟨i, hi, ix⟩, dead⟩ := h
    obtain ⟨z, xz, bottom⟩ := reachable_bottom L covers (E := E) x
    refine ⟨Reach E z, ⟨⟨z, .stay⟩, ?_, ?_, ?_⟩, z,
      ⟨i, hi, append_path ix xz⟩, .stay⟩
    · intro a b za zb
      exact append_path (bottom a za) zb
    · intro a b za ab
      exact .next za ab
    · intro a za ex
      exact dead ⟨a, append_path xz za, ex⟩

end GSD33.LiveClasses
