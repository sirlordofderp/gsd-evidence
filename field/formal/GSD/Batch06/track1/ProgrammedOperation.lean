import Mathlib.GroupTheory.GroupAction.Basic

/- T022 final clause: classify binary operations commuting with a (supplied) monoid
of named endomorphisms when a marked ordered pair can reach every ordered pair. -/
namespace GSD6.Programmed
variable {M X : Type} [Monoid M] [MulAction M X]

def Permitted (a b t : X) : Prop :=
  ∀ g h : M, g • a = h • a → g • b = h • b → g • t = h • t

def Commutes (p : X → X → X) : Prop :=
  ∀ (g : M) x y, p (g • x) (g • y) = g • p x y

theorem method_iff (a b t : X) (program : ∀ x y : X, ∃ g : M, g • a = x ∧ g • b = y) :
    Permitted (M:=M) a b t ↔ ∃! p : X → X → X, Commutes (M:=M) p ∧ p a b = t := by
  classical
  constructor
  · intro ht
    let rep (x y : X) : M := (program x y).choose
    have hr (x y : X) : rep x y • a = x ∧ rep x y • b = y := (program x y).choose_spec
    let p (x y : X) := rep x y • t
    have hval (g : M) : p (g • a) (g • b) = g • t :=
      ht _ _ (hr _ _).1 (hr _ _).2
    have hbase : p a b = t := by simpa using hval (1 : M)
    refine ⟨p,⟨?_,hbase⟩,?_⟩
    · intro g x y
      change rep (g • x) (g • y) • t = g • (rep x y • t)
      rw [← mul_smul]
      exact ht _ _
        (by rw [(hr _ _).1, mul_smul, (hr _ _).1])
        (by rw [(hr _ _).2, mul_smul, (hr _ _).2])
    · rintro f ⟨hc,ht'⟩
      funext x y
      obtain ⟨g,rfl,rfl⟩ := program x y
      rw [hc, ht', hval]
  · rintro ⟨p,⟨hc,hv⟩,_⟩ g h hg hh
    rw [←hv, ← hc, ← hc, hg, hh]
/-- Left-zero elements; law of multiplication is composition, rightmost first. -/
def Zeros (M : Type) [Monoid M] := {r : M // ∀ f : M, r*f = r}
def leftMap (f : M) (z : Zeros M) : Zeros M :=
  ⟨f*z.1,fun k => by rw [mul_assoc, z.2 k]⟩

theorem concrete_forces_intrinsic (points : X) (faithful : ∀ f g : M,
    (∀ x : X, f • x = g • x) → f = g)
    (contains : ∀ x : X, ∃ r : M, ∀ y : X, r • y = x) :
    Nonempty (Zeros M) ∧ ∀ f g : M, (∀ z : Zeros M, leftMap f z = leftMap g z) → f = g := by
  have make (x : X) : ∃ z : Zeros M, ∀ y : X, z.1 • y = x := by
    obtain ⟨r,hr⟩ := contains x
    exact ⟨⟨r,fun k => faithful (r*k) r (fun y => by rw [mul_smul, hr, hr])⟩, hr⟩
  refine ⟨⟨(make points).choose⟩, ?_⟩
  intro f g agree
  apply faithful
  intro x
  obtain ⟨z,hz⟩ := make x
  have h := congrArg (fun u : Zeros M => u.1 • points) (agree z)
  change (f*z.1) • points = (g*z.1) • points at h
  simpa only [mul_smul,hz] using h

theorem intrinsic_realizes (n : Nonempty (Zeros M))
    (separates : ∀ f g : M, (∀ z : Zeros M, leftMap f z = leftMap g z) → f = g) :
    ∃ (X : Type) (_ : Nonempty X) (act : M → X → X),
      (∀ x, act 1 x = x) ∧ (∀ f g x, act (f*g) x = act f (act g x)) ∧
      (∀ f g : M, (∀ x : X, act f x = act g x) → f = g) ∧
      (∀ x : X, ∃ r : M, ∀ y : X, act r y = x) := by
  refine ⟨Zeros M,n,leftMap,fun x => Subtype.ext (one_mul x.1),
    fun f g x => Subtype.ext (mul_assoc f g x.1),separates,?_⟩
  intro x
  exact ⟨x.1,fun y => Subtype.ext (x.2 y.1)⟩
theorem group_boundary {G : Type} [Group G] [Nontrivial G] :
    IsEmpty (Zeros G) ∧ (∀ f g : G, (∀ x : G, f*x=g*x) → f=g) := by
  constructor
  · refine ⟨fun z => ?_⟩
    obtain ⟨a,b,e⟩ := exists_pair_ne G
    exact e (mul_left_cancel ((z.2 a).trans (z.2 b).symm))
  · intro f g h; simpa only [mul_one] using h 1
theorem zeros_equiv_points (points : X) (faithful : ∀ f g : M,
    (∀ x : X, f • x = g • x) → f = g)
    (contains : ∀ x : X, ∃ r : M, ∀ y : X, r • y = x) :
    ∃ e : Zeros M ≃ X, (∀ z x, z.1 • x = e z) ∧
      (∀ f z, e (leftMap f z) = f • e z) := by
  classical
  have constant (z : Zeros M) (x : X) : z.1 • x = z.1 • points := by
    obtain ⟨r,hr⟩ := contains x
    calc
      z.1 • x = z.1 • (r • points) := by rw [hr]
      _ = (z.1*r) • points := (mul_smul _ _ _).symm
      _ = z.1 • points := by rw [z.2]
  let ev : Zeros M → X := fun z => z.1 • points
  have bij : Function.Bijective ev := by
    constructor
    · intro z w he
      exact Subtype.ext (faithful _ _ (fun x => (constant z x).trans (he.trans (constant w x).symm)))
    · intro x
      obtain ⟨r,hr⟩ := contains x
      exact ⟨⟨r,fun k => faithful (r*k) r (fun y => by rw [mul_smul, hr, hr])⟩,hr points⟩
  exact ⟨Equiv.ofBijective ev bij, constant, fun f z => mul_smul f z.1 points⟩
#print axioms zeros_equiv_points
#print axioms group_boundary
#print axioms concrete_forces_intrinsic
#print axioms intrinsic_realizes
#print axioms method_iff
end GSD6.Programmed
