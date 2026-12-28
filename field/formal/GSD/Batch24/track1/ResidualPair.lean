import Init

/- The first (two-sided) paragraph of canonical T020.
   Free words are lists, with no finiteness assumption on the language/image.
   Both comparison maps go from an alternative reachable factorization to the
   two canonical quotients. No contravariant map or hidden realization is used. -/
namespace GSD24.ResidualPair
variable {A Y P F : Type} (χ : List A → Y)

def rowRel : Setoid (List A) where
  r u w := ∀ v, χ (u ++ v) = χ (w ++ v)
  iseqv := ⟨fun _ _ => rfl, fun h v => (h v).symm, fun h k v => (h v).trans (k v)⟩

def colRel : Setoid (List A) where
  r v w := ∀ u, χ (u ++ v) = χ (u ++ w)
  iseqv := ⟨fun _ _ => rfl, fun h u => (h u).symm, fun h k u => (h u).trans (k u)⟩

abbrev Past := Quotient (rowRel χ)
abbrev Future := Quotient (colRel χ)
abbrev past (u : List A) : Past χ := Quotient.mk _ u
abbrev future (v : List A) : Future χ := Quotient.mk _ v

def pairing : Past χ → Future χ → Y :=
  Quotient.lift₂ (fun u v => χ (u ++ v))
    (fun _ v u' _ hr hc => (hr v).trans (hc u'))

def advance (a : A) : Past χ → Past χ :=
  Quotient.lift (fun u => past χ (u ++ [a])) (by
    intro u w h
    apply Quotient.sound
    intro v
    simpa only [List.append_assoc] using h ([a] ++ v))

def prepend (a : A) : Future χ → Future χ :=
  Quotient.lift (fun v => future χ (a :: v)) (by
    intro v w h
    apply Quotient.sound
    intro u
    simpa only [List.append_assoc, List.singleton_append] using h (u ++ [a]))

theorem pairing_at_words (u v : List A) :
    pairing χ (past χ u) (future χ v) = χ (u ++ v) := rfl

theorem slide_letter (a : A) (p : Past χ) (f : Future χ) :
    pairing χ (advance χ a p) f = pairing χ p (prepend χ a f) := by
  refine Quotient.inductionOn₂ p f ?_
  intro u v
  change χ ((u ++ [a]) ++ v) = χ (u ++ (a :: v))
  rw [List.append_assoc]; rfl

def Onto {X Z : Type} (g : X → Z) := ∀ z, ∃ x, g x = z
def OneOne {X Z : Type} (g : X → Z) := ∀ x y, g x = g y → x = y

/-- Reachable alternatives are represented by two *onto* word encodings. -/
structure Realizes (g : List A → P) (h : List A → F) (b : P → F → Y) : Prop where
  leftReach : Onto g
  rightReach : Onto h
  reads : ∀ u v, b (g u) (h v) = χ (u ++ v)

private noncomputable def descend {Z : Type} {e : List A → Z}
    (onto : Onto e) (s : Setoid (List A)) (z : Z) : Quotient s :=
  Quotient.mk s (Classical.choose (onto z))

private theorem descend_word {Z : Type} {e : List A → Z}
    (onto : Onto e) (s : Setoid (List A)) (ker : ∀ u v, e u = e v → s.r u v)
    (u : List A) : descend onto s (e u) = Quotient.mk s u :=
  Quotient.sound (ker _ _ (Classical.choose_spec (onto (e u))))

variable {χ} {g : List A → P} {h : List A → F} {b : P → F → Y}
variable (R : Realizes χ g h b)
noncomputable def toPast : P → Past χ := descend R.leftReach (rowRel χ)
noncomputable def toFuture : F → Future χ := descend R.rightReach (colRel χ)

theorem past_factor (u : List A) : toPast R (g u) = past χ u := by
  apply descend_word
  intro u w e v
  rw [← R.reads, ← R.reads, e]

theorem future_factor (v : List A) : toFuture R (h v) = future χ v := by
  apply descend_word
  intro v w e u
  rw [← R.reads, ← R.reads, e]

theorem onto_pair : Onto (toPast R) ∧ Onto (toFuture R) := by
  constructor
  · intro p
    obtain ⟨u,rfl⟩ := Quotient.exists_rep p
    exact ⟨g u, past_factor R u⟩
  · intro f
    obtain ⟨v,rfl⟩ := Quotient.exists_rep f
    exact ⟨h v, future_factor R v⟩

theorem preserve_pairing (p : P) (f : F) :
    pairing χ (toPast R p) (toFuture R f) = b p f := by
  obtain ⟨u,rfl⟩ := R.leftReach p
  obtain ⟨v,rfl⟩ := R.rightReach f
  rw [past_factor, future_factor, pairing_at_words, R.reads]

/-- Alternative letter maps need only implement the indicated operations on
    the supplied encodings. Empty-word starts are forced by the factor laws. -/
theorem preserve_updates (T : A → P → P) (S : A → F → F)
    (ht : ∀ a u, T a (g u) = g (u ++ [a]))
    (hs : ∀ a v, S a (h v) = h (a :: v)) :
    (∀ a p, toPast R (T a p) = advance χ a (toPast R p)) ∧
    (∀ a f, toFuture R (S a f) = prepend χ a (toFuture R f)) := by
  constructor
  · intro a p
    obtain ⟨u,rfl⟩ := R.leftReach p
    rw [ht, past_factor, past_factor]; rfl
  · intro a f
    obtain ⟨v,rfl⟩ := R.rightReach f
    rw [hs, future_factor, future_factor]; rfl

private theorem snoc_ind {B : List A → Prop} (nil : B []) (snoc : ∀ u a, B u → B (u ++ [a])) :
    ∀ u, B u := by
  have aux : ∀ v : List A, B v.reverse := by
    intro v
    induction v with
    | nil => exact nil
    | cons a v ih => simpa only [List.reverse_cons] using snoc v.reverse a ih
  intro u; simpa using aux u.reverse

theorem unique_from_starts_updates (T : A → P → P) (S : A → F → F)
    (ht : ∀ a u, T a (g u) = g (u ++ [a]))
    (hs : ∀ a v, S a (h v) = h (a :: v))
    (l : P → Past χ) (r : F → Future χ)
    (ls : l (g []) = past χ []) (rs : r (h []) = future χ [])
    (lt : ∀ a p, l (T a p) = advance χ a (l p))
    (rt : ∀ a f, r (S a f) = prepend χ a (r f)) :
    l = toPast R ∧ r = toFuture R := by
  constructor
  · funext p
    obtain ⟨u,rfl⟩ := R.leftReach p
    rw [past_factor]
    refine snoc_ind (B := fun u => l (g u) = past χ u) ls ?_ u
    intro w a ih
    change l (g (w ++ [a])) = past χ (w ++ [a])
    rw [← ht, lt, ih]; rfl
  · funext f
    obtain ⟨v,rfl⟩ := R.rightReach f
    rw [future_factor]
    induction v with
    | nil => exact rs
    | cons a v ih => rw [← hs, rt, ih]; rfl

/-- Exact lost distinctions: the canonical maps collapse precisely identical
    rows, respectively columns, of the alternative pairing. -/
theorem factor_kernels :
    (∀ p q, toPast R p = toPast R q ↔ ∀ f, b p f = b q f) ∧
    (∀ f k, toFuture R f = toFuture R k ↔ ∀ p, b p f = b p k) := by
  constructor
  · intro p q
    constructor
    · intro eq f
      rw [← preserve_pairing R p f, ← preserve_pairing R q f, eq]
    · intro same
      obtain ⟨u,rfl⟩ := R.leftReach p
      obtain ⟨w,rfl⟩ := R.leftReach q
      rw [past_factor, past_factor]
      apply Quotient.sound
      intro v
      rw [← R.reads, ← R.reads]
      exact same (h v)
  · intro f k
    constructor
    · intro eq p
      rw [← preserve_pairing R p f, ← preserve_pairing R p k, eq]
    · intro same
      obtain ⟨v,rfl⟩ := R.rightReach f
      obtain ⟨w,rfl⟩ := R.rightReach k
      rw [future_factor, future_factor]
      apply Quotient.sound
      intro u
      rw [← R.reads, ← R.reads]
      exact same (g u)

theorem reduced_bijections
    (rows : ∀ p q, (∀ f, b p f = b q f) → p = q)
    (cols : ∀ f k, (∀ p, b p f = b p k) → f = k) :
    (OneOne (toPast R) ∧ Onto (toPast R)) ∧ (OneOne (toFuture R) ∧ Onto (toFuture R)) :=
  ⟨⟨fun p q e => rows p q (((factor_kernels R).1 p q).mp e), (onto_pair R).1⟩,
   ⟨fun f k e => cols f k (((factor_kernels R).2 f k).mp e), (onto_pair R).2⟩⟩
end GSD24.ResidualPair
