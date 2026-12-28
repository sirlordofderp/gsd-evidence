import Init.Data.List.Lemmas
import Init.Omega

namespace CSC25.SingletonCatalogue

abbrev Word := List Bool

/-- These are precisely the post-retirement optional words: equal length and
    both boundaries zero. Singleton 1 is mandatory in every world. -/
def Candidate (L : Nat) (u : Word) : Prop :=
  u.length = L ∧ ∃ middle : Word, u = false :: (middle ++ [false])

def StartsZero (u : Word) : Prop := ∃ tail, u = false :: tail

/-- Concatenation from the mandatory 1 and the selected optional words. The
    constructor makes explicit the candidate requirement relevant to parsing. -/
inductive Built (M : Word → Prop) : Word → Prop
  | empty : Built M []
  | one (w : Word) : Built M w → Built M (true :: w)
  | opt (u v : Word) : StartsZero u → M u → Built M v → Built M (u ++ v)

def base (_ : Word) := False
def singleton (u v : Word) : Prop := v = u

/-- First zero and all following bits, if any. -/
def firstZero : Word → Option Word
  | [] => none
  | true :: w => firstZero w
  | false :: w => some (false :: w)

private theorem starts (L : Nat) {u : Word} (h : Candidate L u) : StartsZero u := by
  rcases h.2 with ⟨middle, rfl⟩
  exact ⟨middle ++ [false],rfl⟩

private theorem atFirstZero {u : Word} (h : StartsZero u) (v : Word) :
    firstZero (u ++ v) = some (u ++ v) := by
  rcases h with ⟨tail, rfl⟩
  rfl

private theorem noZeroBuild (M : Word → Prop) {w : Word} (h : firstZero w = none) :
    Built M w := by
  induction w with
  | nil => exact .empty
  | cons b w ih =>
    cases b with
    | false => contradiction
    | true => exact .one w (ih h)

private theorem firstZeroBound {q w : Word} (h : firstZero q = some w) :
    w.length ≤ q.length := by
  induction q with
  | nil => contradiction
  | cons b q ih =>
    cases b with
    | false =>
      have hw : false :: q = w := Option.some.inj h
      rw [← hw]
      exact Nat.le_refl _
    | true => exact Nat.le_trans (ih h) (Nat.le_succ _)

private theorem firstToken {M : Word → Prop} {q : Word} (h : Built M q) :
    firstZero q = none ∨ ∃ u v, M u ∧ firstZero q = some (u ++ v) := by
  induction h with
  | empty => exact Or.inl rfl
  | one _ _ ih => exact ih
  | opt u v hz hm _ _ => exact Or.inr ⟨u,v,hm,atFirstZero hz v⟩

private theorem sameLengthPrefixes {u v x y : Word} (hl : u.length = v.length)
    (h : u ++ x = v ++ y) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      have hh := List.cons.inj h
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [hh.1, ih hl hh.2]

theorem baseline_exact (q : Word) : Built base q ↔ firstZero q = none := by
  constructor
  · intro h
    rcases firstToken h with hz | ⟨_,_,absurd,_⟩
    · exact hz
    · exact False.elim absurd
  · exact noZeroBuild _

/-- A candidate word is accepted precisely when its own token is selected. -/
theorem own_word_test (L : Nat) (M : Word → Prop)
    (legal : ∀ u, M u → Candidate L u) (u : Word) (hu : Candidate L u) :
    Built M u ↔ M u := by
  constructor
  · intro h
    have hself : firstZero u = some u := by simpa using atFirstZero (starts L hu) []
    rcases firstToken h with hz | ⟨v,w,hM,he⟩
    · rw [hself] at hz
      contradiction
    · rw [hself] at he
      have e : u = v ++ w := Option.some.inj he
      have huv := sameLengthPrefixes (x := []) (y := w) (hu.1.trans ((legal v hM).1.symm)) (by simpa using e)
      exact huv.symm ▸ hM
  · intro hm
    simpa using Built.opt u [] (starts L hu) hm Built.empty

/-- Equality of full word responses identifies the selectable catalogue. -/
theorem full_language_identifies_menu (L : Nat) (M N : Word → Prop)
    (legalM : ∀ u, M u → Candidate L u) (legalN : ∀ u, N u → Candidate L u)
    (same : ∀ w, Built M w ↔ Built N w) : ∀ u, M u ↔ N u := by
  intro u
  constructor
  · intro hm
    have hu := legalM u hm
    exact (own_word_test L N legalN u hu).mp ((same u).mp ((own_word_test L M legalM u hu).mpr hm))
  · intro hn
    have hu := legalN u hn
    exact (own_word_test L M legalM u hu).mp ((same u).mpr ((own_word_test L N legalN u hu).mpr hn))

def Separates (q u : Word) : Prop := ¬ Built base q ∧ Built (singleton u) q

private theorem separatingFirst (q u : Word) (h : Separates q u) :
    ∃ v, firstZero q = some (u ++ v) := by
  rcases firstToken h.2 with hz | ⟨w,v,hEq,he⟩
  · exact False.elim (h.1 ((baseline_exact q).mpr hz))
  · change w = u at hEq
    subst w
    exact ⟨v,he⟩

/-- One useful raw query singles out at most one equal-length candidate, and
    it must pay for at least L submitted bits. -/
theorem single_query_charge (L : Nat) (q u v : Word)
    (hu : Candidate L u) (hv : Candidate L v)
    (su : Separates q u) (sv : Separates q v) :
    u = v ∧ L ≤ q.length := by
  rcases separatingFirst q u su with ⟨x,hx⟩
  rcases separatingFirst q v sv with ⟨y,hy⟩
  have h := firstZeroBound hx
  rw [List.length_append, hu.1] at h
  refine ⟨sameLengthPrefixes (hu.1.trans hv.1.symm) (Option.some.inj (hx.symm.trans hy)), ?_⟩
  omega

/-- Querying the candidate itself attains this per-candidate cost. -/
theorem own_query_attains (L : Nat) (u : Word) (hu : Candidate L u) :
    Separates u u ∧ u.length = L := by
  have legal : ∀ v, singleton u v → Candidate L v := by
    intro v h
    change v = u at h
    exact h.symm ▸ hu
  have hself : firstZero u = some u := by simpa using atFirstZero (starts L hu) []
  refine ⟨⟨?_,(own_word_test L (singleton u) legal u hu).mpr rfl⟩,hu.1⟩
  intro hb
  have hz := (baseline_exact u).mp hb
  rw [hself] at hz
  contradiction

/-- If no word on the baseline transcript singles out this alternative, all
    answers on that transcript also fit it. -/
theorem indistinguishable_on_transcript (u : Word) (transcript : List Word) :
    (∀ q, q ∈ transcript → ¬ Separates q u) ↔
      ∀ q, q ∈ transcript → (Built base q ↔ Built (singleton u) q) := by
  constructor
  · intro h q hq
    constructor
    · intro hbase
      exact noZeroBuild _ ((baseline_exact q).mp hbase)
    · intro halt
      by_cases hb : Built base q
      · exact hb
      · exact False.elim (h q hq ⟨hb,halt⟩)
  · intro h q hq hs
    exact hs.1 ((h q hq).mpr hs.2)

/-- On a baseline transcript, one selected distinguishing query per candidate
    must assign distinct raw words to distinct candidates. -/
theorem transcript_injection (L : Nat) (query : {u : Word // Candidate L u} → Word)
    (spec : ∀ u, Separates (query u) u.val) :
    ∀ u v, query u = query v → u = v := by
  intro u v h
  apply Subtype.eq
  exact (single_query_charge L (query u) u.val v.val u.property v.property
    (spec u) (h.symm ▸ spec v)).1

end CSC25.SingletonCatalogue
