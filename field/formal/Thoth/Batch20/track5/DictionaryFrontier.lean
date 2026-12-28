import Init.Data.List.Lemmas

namespace CSC20.DictionaryFrontier

variable {A : Type}

/-- Words fully decomposable into listed tokens, including the empty concatenation. -/
inductive Star (D : List (List A)) : List A → Prop where
  | nil : Star D []
  | add {u t : List A} : Star D u → t ∈ D → Star D (u ++ t)

/-- Strict prefixes of one token (the full token is not listed here). -/
def proper : List A → List (List A)
  | [] => []
  | a :: t => [] :: (proper t).map (fun p => a :: p)

private theorem proper_spec (t p : List A) :
    p ∈ proper t ↔ ∃ b r, t = p ++ b :: r := by
  induction t generalizing p with
  | nil =>
    constructor
    · intro h; exact False.elim (List.not_mem_nil _ h)
    · rintro ⟨b,r,h⟩
      exact False.elim (by simpa using (List.append_eq_nil.mp h.symm).2)
  | cons a t ih =>
    cases p with
    | nil =>
      constructor
      · intro _; exact ⟨a,t,rfl⟩
      · intro _; exact List.Mem.head _
    | cons c s =>
      have hn : c::s ≠ [] := by intro e; cases e
      simp only [proper, List.mem_cons, hn, false_or, List.mem_map,
        List.cons.injEq, List.cons_append, ih]
      constructor
      · rintro ⟨p, ⟨b,r,h⟩, hac, hp⟩
        exact ⟨b, r, hac, hp ▸ h⟩
      · rintro ⟨b,r,hac,h⟩
        exact ⟨s, ⟨b,r,h⟩, hac, rfl⟩

/-- The possible pending suffixes: reset, plus the strict prefixes of all tokens.
    Repetitions in the listing do not affect membership. -/
def positions (D : List (List A)) : List (List A) := [] :: D.bind proper

private theorem position_spec (D : List (List A)) (p : List A) :
    p ∈ positions D ↔ p = [] ∨ ∃ t, t ∈ D ∧ ∃ b r, t = p ++ b :: r := by
  have app (x y : List (List A)) : p ∈ x ++ y ↔ p ∈ x ∨ p ∈ y := by
    induction x with
    | nil => simp
    | cons a t ih => simp [ih, or_assoc]
  have allp : p ∈ D.bind proper ↔ ∃ t, t ∈ D ∧ ∃ b r, t = p ++ b :: r := by
    induction D with
    | nil => simp
    | cons a t ih =>
      rw [List.cons_bind, app, proper_spec, ih]
      constructor
      · rintro (h | ⟨x,hx,hr⟩)
        · exact ⟨a,List.Mem.head _,h⟩
        · exact ⟨x,List.Mem.tail _ hx,hr⟩
      · rintro ⟨x,hx,hr⟩
        rcases List.mem_cons.1 hx with rfl | h
        · exact Or.inl hr
        · exact Or.inr ⟨x,h,hr⟩
  simp only [positions, List.mem_cons, allp]

private theorem predecessor (D : List (List A)) (q : List A) (a : A)
    (h : q ++ [a] ∈ D ∨ q ++ [a] ∈ positions D) : q ∈ positions D := by
  apply (position_spec _ _).2
  right
  cases h with
  | inl h => exact ⟨q ++ [a], h, a, [], rfl⟩
  | inr h =>
    rcases (position_spec _ _).1 h with h | ⟨t, ht, b,r,h⟩
    · exact False.elim (by simpa using (List.append_eq_nil.mp h).2)
    · exact ⟨t, ht, a, b::r, by simpa using h⟩

/-- The semantic frontier asserted in the source. -/
def Active (D : List (List A)) (w p : List A) : Prop :=
  p ∈ positions D ∧ ∃ u, Star D u ∧ w = u ++ p

private theorem nonempty_snoc (t : List A) (h : t ≠ []) : ∃ q a, t = q ++ [a] := by
  induction t with
  | nil => exact (h rfl).elim
  | cons a t ih =>
    cases t with
    | nil => exact ⟨[],a,rfl⟩
    | cons b t =>
      obtain ⟨q,c,hq⟩ := ih (by intro e; cases e)
      exact ⟨a::q,c,congrArg (List.cons a) hq⟩

private theorem star_snoc (D : List (List A)) (nonempty : [] ∉ D) (w : List A) (a : A) :
    Star D (w ++ [a]) ↔ ∃ q, Active D w q ∧ q ++ [a] ∈ D := by
  constructor
  · intro h
    generalize e : w ++ [a] = x at h
    cases h with
    | nil => exact False.elim (by simpa using (List.append_eq_nil.mp e).2)
    | @add u t hu ht =>
      obtain ⟨q,b,hq⟩ := nonempty_snoc t (fun h => nonempty (h ▸ ht))
      subst t
      have he : w ++ [a] = (u ++ q) ++ [b] := by simpa using e
      obtain ⟨hw,hab⟩ := List.append_inj' he rfl
      have ha : a = b := (List.cons.inj hab).1
      subst b
      exact ⟨q, ⟨predecessor D q a (Or.inl ht), u,hu,hw⟩, ht⟩
  · rintro ⟨q, ⟨_,u,hu,hw⟩, h⟩
    rw [hw,List.append_assoc]
    exact Star.add hu h

private theorem active_snoc (D : List (List A)) (nonempty : [] ∉ D) (w : List A) (a : A)
    (p : List A) : Active D (w ++ [a]) p ↔
    (p = [] ∧ ∃ q, Active D w q ∧ q ++ [a] ∈ D) ∨
      (p ∈ positions D ∧ ∃ q, Active D w q ∧ q ++ [a] = p) := by
  constructor
  · rintro ⟨hp,u,hu,he⟩
    by_cases hn : p = []
    · subst p
      have hw : w ++ [a] = u := by simpa using he
      exact Or.inl ⟨rfl, (star_snoc D nonempty w a).1 (hw ▸ hu)⟩
    · obtain ⟨q,b,e⟩ := nonempty_snoc p hn
      subst p
      have e : w ++ [a] = (u ++ q) ++ [b] := by simpa using he
      obtain ⟨hw,hab⟩ := List.append_inj' e rfl
      have ha : a = b := (List.cons.inj hab).1
      subst b
      exact Or.inr ⟨hp,q,⟨predecessor D q a (Or.inr hp), u,hu,hw⟩,rfl⟩
  · rintro (⟨rfl,h⟩ | ⟨hp,q,⟨_,u,hu,hw⟩,rfl⟩)
    · exact ⟨(position_spec _ _).2 (Or.inl rfl), w++[a], (star_snoc D nonempty w a).2 h,
          (List.append_nil _).symm⟩
    · exact ⟨hp, u,hu,by rw [hw,List.append_assoc]⟩

/-- Make both updates independently: a token may also be a proper prefix. -/
def advance [DecidableEq A] (D : List (List A)) (frontier : List (List A)) (a : A) :
    List (List A) :=
  let ext := frontier.map (fun q => q ++ [a])
  let kept := ext.filter (fun p => decide (p ∈ positions D))
  if ext.any (fun p => decide (p ∈ D)) then [] :: kept else kept

def frontier [DecidableEq A] (D : List (List A)) (w : List A) : List (List A) :=
  w.foldl (advance D) [[]]

private theorem advance_spec [DecidableEq A] (D F : List (List A)) (a : A) (p : List A) :
    p ∈ advance D F a ↔
    (p = [] ∧ ∃ q, q ∈ F ∧ q ++ [a] ∈ D) ∨
      (p ∈ positions D ∧ ∃ q, q ∈ F ∧ q ++ [a] = p) := by
  let ext := F.map (fun q => q ++ [a])
  have done : ext.any (fun p => decide (p ∈ D)) = true ↔ ∃ q, q ∈ F ∧ q ++ [a] ∈ D := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t,he,hd⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.1 he
      exact ⟨q,hq,of_decide_eq_true hd⟩
    · rintro ⟨q,hq,hd⟩
      exact ⟨q++[a], List.mem_map_of_mem (fun q => q ++ [a]) hq, decide_eq_true hd⟩
  have keep : p ∈ ext.filter (fun t => decide (t ∈ positions D)) ↔
      p ∈ positions D ∧ ∃ q, q ∈ F ∧ q ++ [a] = p := by
    simp [List.mem_filter,ext,and_comm]
  unfold advance
  change p ∈ (if ext.any _ then _ :: _ else _) ↔ _
  by_cases h : ext.any (fun t => decide (t ∈ D)) = true
  · simp only [if_pos h,List.mem_cons,keep,done.1 h,and_true]
  · rw [if_neg h, keep]
    constructor
    · exact Or.inr
    · rintro (⟨_, hd⟩ | hp)
      · exact (h (done.2 hd)).elim
      · exact hp

/-- Every active suffix in the streaming list, and only those, has a parse witness. -/
theorem frontier_exact [DecidableEq A] (D : List (List A)) (hn : [] ∉ D) (w p : List A) :
    p ∈ frontier D w ↔ Active D w p := by
  have aux (rev : List A) : ∀ p, p ∈ frontier D rev.reverse ↔ Active D rev.reverse p := by
    induction rev with
    | nil =>
      intro p
      constructor
      · intro h
        have hp : p = [] := by simpa [frontier] using h
        subst p
        exact ⟨(position_spec _ _).2 (Or.inl rfl), [], Star.nil, rfl⟩
      · rintro ⟨_,u,_,h⟩
        have hp := (List.append_eq_nil.mp h.symm).2
        simp [frontier,hp]
    | cons a t ih =>
      intro p
      rw [List.reverse_cons]
      have add : frontier D (t.reverse ++ [a]) = advance D (frontier D t.reverse) a := by
        simp [frontier,List.foldl_append]
      rw [add,advance_spec,active_snoc D hn]
      simp only [ih]
  simpa using aux w.reverse p

/-- The reset position is reachable exactly on dictionary-star members. -/
theorem accepts_iff_parsable [DecidableEq A] (D : List (List A)) (hn : [] ∉ D) (w : List A) :
    [] ∈ frontier D w ↔ Star D w := by
  rw [frontier_exact D hn]
  constructor
  · rintro ⟨_,u,hu,he⟩
    have h : w = u := by simpa using he
    exact h ▸ hu
  · intro h
    exact ⟨(position_spec _ _).2 (Or.inl rfl), w,h,(List.append_nil _).symm⟩

/-- The token 0 also starts 01, so the one-letter frontier must keep both options. -/
theorem simultaneous_finish_and_keep :
    frontier [[false], [false,true]] [false] = [[], [false]] := by decide

end CSC20.DictionaryFrontier
