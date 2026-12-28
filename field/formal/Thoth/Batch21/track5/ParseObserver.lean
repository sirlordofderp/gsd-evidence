import Init.Data.List.Lemmas

namespace CSC21.ParseObserver

/-- Tokens named by their literal bit strings (false denotes 0). -/
inductive Token where
  | z | zo | oz
  deriving DecidableEq, Repr

open Token

/-- Concatenate the token spellings in order. -/
def spell : List Token → List Bool
  | [] => []
  | z :: ts => false :: spell ts
  | zo :: ts => false :: true :: spell ts
  | oz :: ts => true :: false :: spell ts

/-- Enumerate exactly the token sequences spelling a given raw word.
    Both branches at an initial 01 must be retained. -/
def parses : List Bool → List (List Token)
  | [] => [[]]
  | [false] => [[z]]
  | [true] => []
  | false :: false :: s => (parses (false :: s)).map (z :: ·)
  | false :: true :: s => (parses (true :: s)).map (z :: ·) ++ (parses s).map (zo :: ·)
  | true :: false :: s => (parses s).map (oz :: ·)
  | true :: true :: _ => []

private theorem mem_app {α : Type} (u v : List α) (x : α) :
    x ∈ u ++ v ↔ x ∈ u ∨ x ∈ v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, or_assoc]

private theorem cons_map_mem (t k : Token) (ts : List Token) (p : List (List Token)) :
    t :: ts ∈ p.map (k :: ·) ↔ k = t ∧ ts ∈ p := by
  simp [List.mem_map, and_left_comm, and_comm, and_assoc]

/-- A listed candidate is a parse iff its concatenated spelling is the original word. -/
theorem mem_parses_iff (ts : List Token) (w : List Bool) :
    ts ∈ parses w ↔ spell ts = w := by
  induction ts generalizing w with
  | nil =>
    cases w with
    | nil => decide
    | cons x s =>
      cases s with
      | nil => cases x <;> decide
      | cons y s => cases x <;> cases y <;> simp [parses,spell,mem_app,List.mem_map]
  | cons t ts ih =>
    cases w with
    | nil => cases t <;> simp [parses,spell]
    | cons x s =>
      cases s with
      | nil =>
        cases t <;> cases x <;> cases ts with
        | nil => decide
        | cons k ks => cases k <;> simp [parses,spell]
      | cons y s =>
        cases t <;> cases x <;> cases y <;> simp [parses,spell,mem_app,cons_map_mem,ih]

/-- No candidate sequence occurs twice in the enumeration. -/
def Distinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Distinct xs

private theorem map_distinct (t : Token) : ∀ ss : List (List Token), Distinct ss →
    Distinct (ss.map (t :: ·)) := by
  intro ss; induction ss with
  | nil => simp [Distinct]
  | cons x xs ih =>
    intro h
    exact ⟨fun hx => h.1 ((cons_map_mem _ _ _ _).1 hx).2, ih h.2⟩

private theorem app_distinct (u v : List (List Token)) (hu : Distinct u)
    (hv : Distinct v) (apart : ∀ x, x ∈ u → x ∉ v) : Distinct (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons x xs ih =>
    constructor
    · intro hx
      rcases (mem_app xs v x).1 hx with hx|hx
      · exact hu.1 hx
      · exact apart x (List.Mem.head _) hx
    · exact ih hu.2 (fun y hy => apart y (List.Mem.tail _ hy))

private theorem disjoint_heads (t k : Token) (hne : t ≠ k) (u v : List (List Token)) :
    ∀ x, x ∈ u.map (t :: ·) → x ∉ v.map (k :: ·) := by
  intro x hx hx'
  rcases List.mem_map.1 hx with ⟨_,_,rfl⟩
  exact hne ((cons_map_mem _ _ _ _).1 hx').1.symm

/-- Together with the membership specification, this proves the list length counts
    actual distinct token sequences for every word. -/
theorem distinct_parses : (w : List Bool) → Distinct (parses w)
  | [] => by simp [parses,Distinct]
  | [false] => by simp [parses,Distinct]
  | [true] => by simp [parses,Distinct]
  | false :: false :: s => map_distinct z _ (distinct_parses (false :: s))
  | false :: true :: s => app_distinct _ _ (map_distinct z _ (distinct_parses (true :: s)))
        (map_distinct zo _ (distinct_parses s)) (disjoint_heads z zo (by decide) _ _)
  | true :: false :: s => map_distinct oz _ (distinct_parses s)
  | true :: true :: _ => by simp [parses,Distinct]

/-- Literal dictionary-star membership, without assuming any particular segmentation. -/
def Member (w : List Bool) : Prop := ∃ ts, spell ts = w

private theorem member_iff_nonempty (w : List Bool) : Member w ↔ parses w ≠ [] := by
  constructor
  · rintro ⟨ts,h⟩ e
    have h' := (mem_parses_iff ts w).2 h
    rw [e] at h'
    exact List.not_mem_nil ts h'
  · intro h
    cases e : parses w with
    | nil => exact (h e).elim
    | cons ts tl =>
      refine ⟨ts,(mem_parses_iff ts w).1 ?_⟩
      rw [e]
      exact List.Mem.head _

private theorem map_cons_ne_nil (t : Token) (ss : List (List Token)) :
    ss.map (t :: ·) ≠ [] ↔ ss ≠ [] := by
  cases ss <;> simp

private theorem nonempty_app (u v : List (List Token)) :
    u ++ v ≠ [] ↔ u ≠ [] ∨ v ≠ [] := by
  cases u <;> cases v <;> simp

private theorem zero_prefix (w : List Bool) (h : Member w) : Member (false :: w) := by
  obtain ⟨ts, rfl⟩ := h
  exact ⟨z :: ts,rfl⟩

/-- The two equal-length histories have the same Boolean answer after every raw suffix. -/
theorem same_membership_future (s : List Bool) :
    Member ([false,false,false] ++ s) ↔ Member ([false,true,false] ++ s) := by
  change Member (false :: false :: false :: s) ↔ Member (false :: true :: false :: s)
  simp only [member_iff_nonempty, parses, List.append_eq_nil, not_and, map_cons_ne_nil]
  rw [nonempty_app]
  simp only [map_cons_ne_nil]
  constructor
  · exact Or.inr
  · rintro (h|h)
    · exact (member_iff_nonempty _).1 (zero_prefix _ ((member_iff_nonempty _).2 h))
    · exact h

/-- Explicit complete parses of both histories, not just a count from sample runs. -/
theorem complete_parse_lists :
    parses [false,false,false] = [[z,z,z]] ∧
    parses [false,true,false] = [[z,oz],[zo,z]] := by decide

/-- An observer also reporting count parity distinguishes the two at the present endpoint. -/
theorem different_count_parity :
    (parses [false,false,false]).length % 2 = 1 ∧
    (parses [false,true,false]).length % 2 = 0 := by decide

/-- Equal answers at every suffix for the two contracts, compared on the same raw words. -/
def BoolEq (u v : List Bool) : Prop := ∀ s, Member (u ++ s) ↔ Member (v ++ s)
def AugEq (u v : List Bool) : Prop := ∀ s,
  (Member (u ++ s) ↔ Member (v ++ s)) ∧
  (parses (u ++ s)).length % 2 = (parses (v ++ s)).length % 2

/-- The augmented equivalence relation is strictly finer, even when its counterexample
    is required to consist of histories of the same length. -/
theorem strict_refinement :
    (∀ u v, AugEq u v → BoolEq u v) ∧
    ∃ u v : List Bool, u.length = v.length ∧ BoolEq u v ∧ ¬AugEq u v := by
  refine ⟨fun _ _ h s => (h s).1, [false,false,false], [false,true,false], rfl,
    same_membership_future, ?_⟩
  intro h
  have both := (h []).2
  have hne : (parses [false,false,false]).length % 2 ≠
      (parses [false,true,false]).length % 2 := by decide
  exact hne (by simpa using both)

end CSC21.ParseObserver
