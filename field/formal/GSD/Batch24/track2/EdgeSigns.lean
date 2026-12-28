import Lean

namespace GSD24.EdgeSigns

/-- Edges are observed without a sign orientation; connectivity below allows
traversing an edge in either direction. Bool encodes sign by its exponent. -/
inductive Reach {V : Type} (E : V → V → Prop) (a : V) : V → Prop where
  | root : Reach E a a
  | along {u v} : Reach E a u → (E u v ∨ E v u) → Reach E a v

def edgePanel {V : Type} (E : V → V → Prop) (x : V → Bool)
    (p : {p : V × V // E p.1 p.2}) : Bool :=
  Bool.xor (x p.val.1) (x p.val.2)

private theorem diff_at_ends (a b c d : Bool)
    (h : Bool.xor a b = Bool.xor c d) : Bool.xor a c = Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

private theorem recover_bit (a b : Bool) : (Bool.xor (Bool.xor a b) b) = a := by
  cases a <;> cases b <;> rfl

/-- Equality of edge records propagates equality of the pointwise difference
along every path. It is not necessary to enumerate paths. -/
theorem path_offset {V : Type} {E : V → V → Prop} {a v : V} {x y : V → Bool}
    (h : edgePanel E x = edgePanel E y) (p : Reach E a v) :
    Bool.xor (x a) (y a) = Bool.xor (x v) (y v) := by
  induction p with
  | root => rfl
  | @along u w _ ew ih =>
    apply ih.trans
    cases ew with
    | inl e => exact diff_at_ends _ _ _ _ (congrFun h ⟨(u,w),e⟩)
    | inr e => exact (diff_at_ends _ _ _ _ (congrFun h ⟨(w,u),e⟩)).symm

/-- A rooted connected graph has exactly the common-global-flip ambiguity. -/
theorem edge_fiber {V : Type} {E : V → V → Prop} {a : V}
    (conn : ∀ v, Reach E a v) (x y : V → Bool) :
    edgePanel E x = edgePanel E y ↔ ∃ b : Bool, ∀ v, x v = Bool.xor b (y v) := by
  constructor
  · intro h
    refine ⟨Bool.xor (x a) (y a), ?_⟩
    intro v
    rw [path_offset h (conn v), recover_bit]
  · rintro ⟨b,h⟩
    funext p
    simp only [edgePanel, h]
    cases b <;> cases y p.val.1 <;> cases y p.val.2 <;> rfl

/-- One site observation and the edge panel uniquely fix the whole state. -/
theorem one_site_fixes {V : Type} {E : V → V → Prop} {a : V}
    (conn : ∀ v, Reach E a v) (x y : V → Bool)
    (h : edgePanel E x = edgePanel E y) (ha : x a = y a) : x = y := by
  funext v
  have eqv := path_offset h (conn v)
  rw [ha] at eqv
  cases e₁ : y a <;> cases e₂ : x v <;> cases e₃ : y v <;> simp [e₁,e₂,e₃] at eqv ⊢

/-- For any graph with a selected vertex, even an arbitrary nonlinear
decoder of its complete pair panel cannot output the sign at that site. -/
theorem no_site_decoder {V : Type} (E : V → V → Prop) (a : V) :
    ¬ ∃ dec : ({p : V × V // E p.1 p.2} → Bool) → Bool,
      ∀ x : V → Bool, dec (edgePanel E x) = x a := by
  rintro ⟨dec,h⟩
  have same : edgePanel E (fun _ => false) = edgePanel E (fun _ => true) := by
    funext p; rfl
  have bad := (h (fun _ => false)).symm.trans ((congrArg dec same).trans (h (fun _ => true)))
  contradiction

/-- Index all nonroot sites by V. Normalizing by the root sign stores one
bit at every nonroot site, and no bit at the root. -/
def normAtRoot {V : Type} (x : Option V → Bool) (v : V) : Bool :=
  Bool.xor (x none) (x (some v))

/-- The normalized coordinates separate exactly the same states as the
connected edge panel: not a claim about the number of measured edges. -/
theorem normalized_exact {V : Type} {E : Option V → Option V → Prop}
    (conn : ∀ v, Reach E none v) (x y : Option V → Bool) :
    edgePanel E x = edgePanel E y ↔ normAtRoot x = normAtRoot y := by
  constructor
  · intro h
    funext v
    exact diff_at_ends _ _ _ _ (path_offset h (conn (some v)))
  · intro h
    apply (edge_fiber conn x y).mpr
    refine ⟨Bool.xor (x none) (y none), ?_⟩
    intro i
    cases i with
    | none => exact (recover_bit _ _).symm
    | some v =>
      have rev := diff_at_ends _ _ _ _ (show Bool.xor (x none) (x (some v)) =
        Bool.xor (y none) (y (some v)) from congrFun h v)
      rw [rev, recover_bit]

/-- Every normalized assignment is realized, so the exact panel quotient
has the entire Boolean cube indexed by the nonroot vertices as its labels. -/
theorem normalized_onto {V : Type} (z : V → Bool) :
    ∃ x : Option V → Bool, normAtRoot x = z := by
  refine ⟨fun w => match w with | none => false | some v => z v, ?_⟩
  funext v
  cases h : z v <;> simp [normAtRoot,h]

end GSD24.EdgeSigns
