import Lean

/- BRG-031. A choice is a function on the *actual orbit*, not on words
or labelled group elements. A candidate may depend on the source point. -/
namespace GSD29.OrbitChoice

structure GroupLaw (G : Type u) where
  e : G
  op : G → G → G
  inv : G → G
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  unitL : ∀ g, op e g = g
  unitR : ∀ g, op g e = g
  invL : ∀ g, op (inv g) g = e
  invR : ∀ g, op g (inv g) = e

structure Action {G : Type u} (K : GroupLaw G) (X : Type v) where
  act : G → X → X
  unit : ∀ x, act K.e x = x
  mult : ∀ g h x, act (K.op g h) x = act g (act h x)

variable {G : Type u} {X : Type v} {Y : Type w} {K : GroupLaw G}
variable (A : Action K X) (B : Action K Y)

def Orbit (x : X) := { z : X // ∃ g, A.act g x = z }
def atG (x : X) (g : G) : Orbit A x := ⟨A.act g x, g, rfl⟩
def base (x : X) : Orbit A x := ⟨x, K.e, A.unit x⟩
def shift {x : X} (g : G) (z : Orbit A x) : Orbit A x :=
  ⟨A.act g z.val, by
    obtain ⟨h, hh⟩ := z.property
    exact ⟨K.op g h, by rw [A.mult, hh]⟩⟩

def Compatible (allowed : X → Y → Prop) : Prop :=
  ∀ g z y, allowed z y → allowed (A.act g z) (B.act g y)

def FixedAt (x : X) (y : Y) : Prop :=
  ∀ h, A.act h x = x → B.act h y = y

def Role {x : X} (allowed : X → Y → Prop) (f : Orbit A x → Y) : Prop :=
  (∀ z, allowed z.val (f z)) ∧ ∀ g z, f (shift A g z) = B.act g (f z)

theorem transport_independent (x : X) (y : Y) (hfix : FixedAt A B x y)
    {g h : G} (heq : A.act g x = A.act h x) : B.act g y = B.act h y := by
  have same : A.act (K.op (K.inv h) g) x = x := by
    rw [A.mult, heq, ← A.mult, K.invL, A.unit]
  have fy := hfix _ same
  calc
    B.act g y = B.act h (B.act (K.op (K.inv h) g) y) := by
      rw [← B.mult, ← K.assoc, K.invR, K.unitL]
    _ = B.act h y := congrArg (B.act h) fy

theorem eval_at_base {allowed : X → Y → Prop} {x : X} {f : Orbit A x → Y}
    (hf : Role A B allowed f) :
    allowed x (f (base A x)) ∧ FixedAt A B x (f (base A x)) := by
  refine ⟨hf.1 (base A x), ?_⟩
  intro h hx
  have he : shift A h (base A x) = base A x := Subtype.eq hx
  exact (hf.2 h _).symm.trans (congrArg f he)

theorem realize_fixed {allowed : X → Y → Prop} (C : Compatible A B allowed)
    {x : X} {y : Y} (hy : allowed x y) (hfix : FixedAt A B x y) :
    ∃ f : Orbit A x → Y, Role A B allowed f ∧ f (base A x) = y := by
  let repr := fun z : Orbit A x => Classical.choose z.property
  have repr_ok : ∀ z : Orbit A x, A.act (repr z) x = z.val :=
    fun z => Classical.choose_spec z.property
  let f := fun z : Orbit A x => B.act (repr z) y
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro z
    have hz := C (repr z) x y hy
    rw [repr_ok z] at hz
    exact hz
  · intro g z
    change B.act (repr (shift A g z)) y = B.act g (B.act (repr z) y)
    rw [← B.mult]
    apply transport_independent A B x y hfix
    rw [repr_ok, A.mult, repr_ok]
    rfl
  · change B.act (repr (base A x)) y = y
    exact hfix _ (repr_ok (base A x))

theorem equivariant_role_iff {allowed : X → Y → Prop} (C : Compatible A B allowed) (x : X) :
    (∃ f : Orbit A x → Y, Role A B allowed f) ↔ ∃ y, allowed x y ∧ FixedAt A B x y := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f (base A x), eval_at_base A B hf⟩
  · rintro ⟨y, hy, hfix⟩
    obtain ⟨f, hf, _⟩ := realize_fixed A B C hy hfix
    exact ⟨f, hf⟩

theorem role_determined {allowed : X → Y → Prop} {x : X} {f k : Orbit A x → Y}
    (hf : Role A B allowed f) (hk : Role A B allowed k) (he : f (base A x) = k (base A x)) :
    f = k := by
  funext z
  obtain ⟨h, hh⟩ := z.property
  have eqz : shift A h (base A x) = z := Subtype.eq hh
  rw [← eqz, hf.2, hk.2, he]

/- If there are only two allowed sides, exchanging them via a symmetry
of the *source* blocks selection. An unrelated swap that moves the source
point need not obstruct anything. No compatibility assumption is needed
in this negative direction. -/
theorem swap_two_blocks {allowed : X → Y → Prop} {x : X} {p q : Y}
    (hpq : p ≠ q) (two : ∀ y, allowed x y → y = p ∨ y = q)
    (s : G) (sx : A.act s x = x) (sp : B.act s p = q) (sq : B.act s q = p) :
    ¬ ∃ f : Orbit A x → Y, Role A B allowed f := by
  rintro ⟨f, hf⟩
  let y := f (base A x)
  have h := eval_at_base A B hf
  have hy : B.act s y = y := h.2 s sx
  rcases two y h.1 with h | h
  · rw [h, sp] at hy
    exact hpq hy.symm
  · rw [h, sq] at hy
    exact hpq hy

/- Concrete two-sided orientation witness and control, with exactly the
same action on target sides in both examples. -/
def c2 : GroupLaw Bool where
  e := false
  op := Bool.xor
  inv := id
  assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  unitL := by intro a; cases a <;> rfl
  unitR := by intro a; cases a <;> rfl
  invL := by intro a; cases a <;> rfl
  invR := by intro a; cases a <;> rfl

def point : Action c2 Unit where
  act := fun _ a => a
  unit := by intro; rfl
  mult := by intros; rfl

def sides : Action c2 Bool where
  act := Bool.xor
  unit := by intro a; cases a <;> rfl
  mult := by intro g h a; cases g <;> cases h <;> cases a <;> rfl

theorem orientation_obstructed :
    ¬ ∃ f : Orbit point () → Bool, Role point sides (fun _ _ => True) f := by
  exact swap_two_blocks point sides (p := false) (q := true) (by decide)
    (by intro y _; cases y <;> simp) true rfl rfl rfl

theorem unpinned_swap_allows_role :
    ∃ f : Orbit sides false → Bool, Role sides sides (fun _ _ => True) f := by
  exact ⟨fun z => z.val, ⟨fun _ => True.intro, fun _ _ => rfl⟩⟩

end GSD29.OrbitChoice
