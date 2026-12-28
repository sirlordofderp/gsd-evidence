import Mathlib.Tactic

/-! BRG-030 (forward direction). Exact attachment counts in a fixed finite
system of total named unary operations. -/
namespace GSD39.UnaryAttachments

universe u v w t z
variable {A : Type u} {X : Type v} {P : Type w} {B : Type t}

def Attachments (step : A → X → X) (onPart : A → P → P)
    (includeB : B → P) (boundary : B → X) :=
  {f : P ↪ X // (∀ a p, f (onPart a p) = step a (f p)) ∧
    ∀ b, f (includeB b) = boundary b}

def Commutes (step : A → X → X) (e : X ≃ X) : Prop :=
  ∀ a x, e (step a x) = step a (e x)

private theorem inverse_intertwines {Y : Type z}
    {step : A → X → X} {other : A → Y → Y} {e : X ≃ Y}
    (hc : ∀ a x, e (step a x) = other a (e x)) :
    ∀ a y, e.symm (other a y) = step a (e.symm y) := by
  intro a x
  apply e.injective
  rw [e.apply_symm_apply, hc, e.apply_symm_apply]

/-- Composition with an ambient commuting permutation is a bijection of
attachment fibers. It has an inverse even when the fibers are empty. -/
def transport {Y : Type z} (step : A → X → X) (other : A → Y → Y) (onPart : A → P → P)
    (i : B → P) (b : B → X) (b' : B → Y) (e : X ≃ Y)
    (hc : ∀ a x, e (step a x) = other a (e x))
    (hb : ∀ j, e (b j) = b' j) :
    Attachments step onPart i b ≃ Attachments other onPart i b' where
  toFun f := by
    refine ⟨f.val.trans e.toEmbedding, ?_, ?_⟩
    · intro a p
      change e (f.val (onPart a p)) = other a (e (f.val p))
      rw [f.property.1 a p, hc]
    · intro j
      change e (f.val (i j)) = b' j
      rw [f.property.2 j, hb]
  invFun f := by
    refine ⟨f.val.trans e.symm.toEmbedding, ?_, ?_⟩
    · intro a p
      change e.symm (f.val (onPart a p)) = step a (e.symm (f.val p))
      rw [f.property.1 a p, inverse_intertwines hc]
    · intro j
      change e.symm (f.val (i j)) = b j
      rw [f.property.2 j, ← hb, e.symm_apply_apply]
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro p
    exact e.symm_apply_apply (f.val p)
  right_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro p
    exact e.apply_symm_apply (f.val p)

/-- Counting real attachment fibers without a positive-count premise;
neither side uses a selected witness from the fiber. -/
theorem attachment_counts [Finite P] [Finite X]
    (step : A → X → X) (onPart : A → P → P) (i : B → P)
    (b b' : B → X) (e : X ≃ X) (hc : Commutes step e)
    (hb : ∀ j, e (b j) = b' j) :
    Nat.card (Attachments step onPart i b) = Nat.card (Attachments step onPart i b') :=
  Nat.card_congr (transport step step onPart i b b' e hc hb)

/-- Closed-subaction extension implies equality for the two given boundary
embeddings. The isomorphism of their embedded images is implicit in the
hypothesis that the corresponding boundary maps have a commuting extension. -/
theorem uniform_when_boundary_extends [Finite P] [Finite X]
    (step : A → X → X) (onPart : A → P → P) (i : B → P)
    (Boundary : (B ↪ X) → Prop)
    (canExtend : ∀ b b' : B ↪ X, Boundary b → Boundary b' →
      ∃ e : X ≃ X, Commutes step e ∧ ∀ j, e (b j) = b' j) :
    ∀ b b' : B ↪ X, Boundary b → Boundary b' →
      Nat.card (Attachments step onPart i b) = Nat.card (Attachments step onPart i b') := by
  intro b b' hb hb'
  obtain ⟨e, he, eq⟩ := canExtend b b' hb hb'
  exact attachment_counts step onPart i b b' e he eq

def Closed (step : A → X → X) (U : Set X) : Prop :=
  ∀ a x, x ∈ U → step a x ∈ U

def closedStep (step : A → X → X) {U : Set X} (hU : Closed step U) (a : A) (x : U) : U :=
  ⟨step a x.val, hU a x.val x.property⟩

def ClosedExtension (step : A → X → X) : Prop :=
  ∀ (U V : Set X) (hU : Closed step U) (e : U ≃ V),
    Closed step V →
    (∀ a x, (e (closedStep step hU a x)).val = step a (e x).val) →
    ∃ E : X ≃ X, Commutes step E ∧ ∀ x : U, E x.val = (e x).val

/-- Both boundary images are genuinely closed subactions. The image
isomorphism sends the mark b j to b' j, so an ambient extension of it
transports every attachment. No arbitrary boundary transport is assumed. -/
theorem necessity_of_uniformity [Finite P] [Finite X]
    (step : A → X → X) (onPart : A → P → P) (onB : A → B → B) (i : B → P)
    (canExtend : ClosedExtension step) (b b' : B ↪ X)
    (hb : ∀ a j, b (onB a j) = step a (b j))
    (hb' : ∀ a j, b' (onB a j) = step a (b' j)) :
    Nat.card (Attachments step onPart i b) = Nat.card (Attachments step onPart i b') := by
  let U := Set.range b
  let V := Set.range b'
  have hU : Closed step U := by
    rintro a _ ⟨j,rfl⟩
    exact ⟨onB a j, hb a j⟩
  have hV : Closed step V := by
    rintro a _ ⟨j,rfl⟩
    exact ⟨onB a j, hb' a j⟩
  let eb : B ≃ U := Equiv.ofInjective b b.injective
  let eb' : B ≃ V := Equiv.ofInjective b' b'.injective
  have rb (j : B) : (eb j).val = b j := rfl
  have rb' (j : B) : (eb' j).val = b' j := rfl
  have sb (a : A) (j : B) : closedStep step hU a (eb j) = eb (onB a j) :=
    Subtype.ext (hb a j).symm
  let e : U ≃ V := eb.symm.trans eb'
  have same (j : B) : e (eb j) = eb' j := by
    change eb' (eb.symm (eb j)) = eb' j
    rw [eb.symm_apply_apply]
  have e_commutes : ∀ a x, (e (closedStep step hU a x)).val = step a (e x).val := by
    intro a x
    obtain ⟨j,rfl⟩ := eb.surjective x
    rw [sb, same, same, rb', rb', hb']
  obtain ⟨E, he, hmark⟩ := canExtend U V hU e hV e_commutes
  apply attachment_counts step onPart i b b' E he
  intro j
  rw [← rb j, hmark, same, rb']

def InsideAttachments (step : A → X → X) (onPart : A → P → P) (i : B → P)
    (U : Set X) (b : B → U) :=
  {f : Attachments step onPart i (fun j => (b j).val) // ∀ p, f.val p ∈ U}

private def restrictInside (step : A → X → X) (onPart : A → P → P)
    (i : B → P) (U : Set X) (hU : Closed step U) (b : B → U) :
    InsideAttachments step onPart i U b ≃ Attachments (closedStep step hU) onPart i b where
  toFun f := by
    refine ⟨⟨fun p => ⟨f.val.val p, f.property p⟩, ?_⟩, ?_, ?_⟩
    · intro x y h
      exact f.val.val.injective (congrArg (fun q : U => q.val) h)
    · intro a p
      exact Subtype.ext (f.val.property.1 a p)
    · intro j
      exact Subtype.ext (f.val.property.2 j)
  invFun f := by
    refine ⟨⟨⟨fun p => (f.val p).val, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro x y h
      exact f.val.injective (Subtype.ext h)
    · intro a p
      exact congrArg (fun q : U => q.val) (f.property.1 a p)
    · intro j
      exact congrArg (fun q : U => q.val) (f.property.2 j)
    · exact fun p => (f.val p).property
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Function.Embedding.ext
    intro p
    rfl
  right_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro p
    rfl

/-- Occupied attachment counts agree under a closed-subaction isomorphism,
with no assumption that the local isomorphism extends to the ambient set. -/
theorem occupied_counts [Finite P] [Finite X]
    (step : A → X → X) (onPart : A → P → P) (i : B → P)
    (U V : Set X) (hU : Closed step U) (hV : Closed step V) (b : B → U) (b' : B → V)
    (e : U ≃ V) (hc : ∀ a x, e (closedStep step hU a x) = closedStep step hV a (e x))
    (hb : ∀ j, e (b j) = b' j) :
    Nat.card (InsideAttachments step onPart i U b) =
      Nat.card (InsideAttachments step onPart i V b') :=
  Nat.card_congr ((restrictInside step onPart i U hU b).trans
    ((transport (closedStep step hU) (closedStep step hV) onPart i b b' e hc hb).trans
      (restrictInside step onPart i V hV b').symm))

def run (step : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => run step w (step a x)

private theorem closed_run {step : A → X → X} {U : Set X} (hU : Closed step U)
    (word : List A) {x : X} (h : x ∈ U) : run step word x ∈ U := by
  induction word generalizing x with
  | nil => exact h
  | cons a _ ih => exact ih (hU a x h)

private theorem commute_run {step : A → X → X} {onPart : A → P → P} {f : P → X}
    (hf : ∀ a p, f (onPart a p) = step a (f p)) (word : List A) (p : P) :
    f (run onPart word p) = run step word (f p) := by
  induction word generalizing p with
  | nil => rfl
  | cons a word ih =>
    change f (run onPart word (onPart a p)) = run step word (step a (f p))
    rw [ih, hf]

/-- A commuting image of a strongly connected part cannot meet both a
closed subset and its complement. Mutual reachability is on named words,
not merely agreement of outputs or of row counts. -/
theorem closed_set_no_crossing (step : A → X → X) (onPart : A → P → P)
    (C : Set P) (U : Set X) (hU : Closed step U)
    (connected : ∀ p ∈ C, ∀ q ∈ C, ∃ w, run onPart w p = q)
    (f : P → X) (hf : ∀ a p, f (onPart a p) = step a (f p)) :
    (∀ p ∈ C, f p ∈ U) ∨ (∀ p ∈ C, f p ∉ U) := by
  classical
  by_cases hit : ∃ p ∈ C, f p ∈ U
  · obtain ⟨p, hp, hfp⟩ := hit
    left
    intro q hq
    obtain ⟨w, hw⟩ := connected p hp q hq
    have hr := closed_run hU w hfp
    rwa [← commute_run hf, hw] at hr
  · exact Or.inr (fun p hp hu => hit ⟨p,hp,hu⟩)

/-- Conditional local gluing. Domain overlap agreement and cross-range
separation are explicit premises; it does not find another attachment. -/
theorem glue_closed (step : A → X → X) (U V : Set X)
    (hU : Closed step U) (hV : Closed step V)
    (f : U ↪ X) (g : V ↪ X)
    (hf : ∀ a x, f (closedStep step hU a x) = step a (f x))
    (hg : ∀ a x, g (closedStep step hV a x) = step a (g x))
    (overlap : ∀ (x : X) (hu : x ∈ U) (hv : x ∈ V), f ⟨x,hu⟩ = g ⟨x,hv⟩)
    (apart : ∀ (x : U) (y : V), y.val ∉ U → f x ≠ g y) :
    ∃ (huv : Closed step (U ∪ V)) (k : (U ∪ V : Set X) ↪ X),
      (∀ a z, k (closedStep step huv a z) = step a (k z)) ∧
      (∀ x : U, k ⟨x.val, Or.inl x.property⟩ = f x) ∧
      (∀ y : V, k ⟨y.val, Or.inr y.property⟩ = g y) := by
  classical
  have huv : Closed step (U ∪ V) := by
    intro a x hx
    exact hx.elim (fun hu => Or.inl (hU a x hu)) (fun hv => Or.inr (hV a x hv))
  let kfun : (U ∪ V : Set X) → X := fun z =>
    if hu : z.val ∈ U then f ⟨z.val,hu⟩ else g ⟨z.val,z.property.resolve_left hu⟩
  have left (z : (U ∪ V : Set X)) (hz : z.val ∈ U) :
      kfun z = f ⟨z.val,hz⟩ := dif_pos hz
  have right (z : (U ∪ V : Set X)) (hz : z.val ∈ V) :
      kfun z = g ⟨z.val,hz⟩ := by
    by_cases h : z.val ∈ U
    · exact (left z h).trans (overlap z.val h hz)
    · exact dif_neg h
  have hinj : Function.Injective kfun := by
    intro z z' eq
    by_cases h : z.val ∈ U <;> by_cases h' : z'.val ∈ U
    · rw [left z h, left z' h'] at eq
      exact Subtype.ext (congrArg (fun a : U => a.val) (f.injective eq))
    · have hv' := z'.property.resolve_left h'
      rw [left z h, right z' hv'] at eq
      exact (apart _ _ h' eq).elim
    · have hv := z.property.resolve_left h
      rw [right z hv, left z' h'] at eq
      exact (apart _ _ h eq.symm).elim
    · have hv := z.property.resolve_left h
      have hv' := z'.property.resolve_left h'
      rw [right z hv, right z' hv'] at eq
      exact Subtype.ext (congrArg (fun a : V => a.val) (g.injective eq))
  refine ⟨huv, ⟨kfun,hinj⟩, ?_, fun x => left _ x.property, fun y => right _ y.property⟩
  intro a z
  change kfun (closedStep step huv a z) = step a (kfun z)
  rcases z.property with hz | hz
  · rw [left z hz, left (closedStep step huv a z) (hU a z.val hz)]
    exact hf a ⟨z.val,hz⟩
  · rw [right z hz, right (closedStep step huv a z) (hV a z.val hz)]
    exact hg a ⟨z.val,hz⟩


end GSD39.UnaryAttachments
