import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Basic

namespace CSC19.IrreducibleAutomaton

variable {A S : Type} (step : S → A → S) (start : S) (accept : S → Bool)

/-- Original deterministic read, starting at the original reset. -/
def run (w : List A) : S := w.foldl step start

/-- A strict cut has a nonempty accepted left word and a nonempty tail. -/
def Cut (w : List A) (s : S) : Prop :=
  ∃ l r : List A, w = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧ accept (run step start l) = true ∧
    run step start r = s

private theorem cut_snoc (w : List A) (a : A) (s : S) :
    Cut step start accept (w ++ [a]) s ↔
      (∃ r, Cut step start accept w r ∧ step r a = s) ∨
      (w ≠ [] ∧ accept (run step start w) = true ∧ step start a = s) := by
  constructor
  · rintro ⟨l, r, eq, hl, hr, ha, hs⟩
    induction r using List.reverseRecOn with
    | nil => exact (hr rfl).elim
    | append_singleton t b _ =>
        have h : w ++ [a] = (l ++ t) ++ [b] := by
          simpa only [List.append_assoc] using eq
        obtain ⟨hleft, hright⟩ := List.append_inj' h rfl
        have hab : a = b := by simpa using hright
        subst b
        have hs' : step (run step start t) a = s := by
          simpa [run, List.foldl_append] using hs
        by_cases ht : t = []
        · subst t
          simp only [List.append_nil] at hleft
          subst w
          exact Or.inr ⟨hl, ha, hs'⟩
        · exact Or.inl ⟨run step start t, ⟨l, t, hleft, hl, ht, ha, rfl⟩, hs'⟩
  · rintro (⟨r, ⟨l, t, he, hl, ht, ha, hrun⟩, hs⟩ | ⟨hne, ha, hs⟩)
    · refine ⟨l, t ++ [a], ?_, hl, List.append_ne_nil_of_left_ne_nil _ _ ht, ha, ?_⟩
      · rw [he, List.append_assoc]
      · have q : run step start (t ++ [a]) = step (run step start t) a := by
          simp [run, List.foldl_append]
        rw [q, hrun, hs]
    · exact ⟨w, [a], rfl, hne, by simp, ha, hs⟩

private theorem no_initial_cut (s : S) : ¬Cut step start accept [] s := by
  rintro ⟨l, r, he, hl, _, _, _⟩
  exact List.append_ne_nil_of_left_ne_nil l r hl he.symm

/-- The empty-prefix state is distinguished from all pairs (q,B). -/
abbrev State (S : Type) := Option (S × Finset S)

def advance [DecidableEq S] : State S → A → State S
  | none, a => some (step start a, ∅)
  | some (q, b), a =>
      let b' := b.image (fun s => step s a)
      some (step q a, if accept q then insert (step start a) b' else b')

def summary [DecidableEq S] (w : List A) : State S :=
  w.foldl (advance step start accept) none

theorem summary_of_nonempty [DecidableEq S] (w : List A) (hw : w ≠ []) :
    ∃ b, summary step start accept w = some (run step start w, b) ∧
      ∀ s, s ∈ b ↔ Cut step start accept w s := by
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton w a ih =>
    by_cases h : w = []
    · subst w
      refine ⟨∅, rfl, fun s => ?_⟩
      rw [cut_snoc]
      simp [no_initial_cut]
    · obtain ⟨b, hb, hcuts⟩ := ih h
      have hs : summary step start accept (w ++ [a]) =
          advance step start accept (summary step start accept w) a := by
        simp [summary, List.foldl_append]
      have hr : run step start (w ++ [a]) = step (run step start w) a := by
        simp [run, List.foldl_append]
      rw [hs, hb, hr]
      let b' := b.image (fun s => step s a)
      have himage (s : S) : s ∈ b' ↔
          ∃ r, Cut step start accept w r ∧ step r a = s := by
        simp only [b', Finset.mem_image, hcuts]
      by_cases ha : accept (run step start w) = true
      · refine ⟨insert (step start a) b', by simp [advance, ha, b'], fun s => ?_⟩
        rw [cut_snoc, Finset.mem_insert, himage]
        simp [h, ha, eq_comm, or_comm]
      · refine ⟨b', by simp [advance, ha, b'], fun s => ?_⟩
        rw [himage, cut_snoc]
        simp [ha]

/-- Output predicate of the constructed deterministic automaton. -/
def AcceptSummary (accept : S → Bool) : State S → Prop
  | none => False
  | some (q, b) => accept q = true ∧ ∀ s ∈ b, accept s ≠ true

/-- Acceptance is exactly membership in P with no split into two words in P. -/
theorem recognizes_irreducibles [DecidableEq S] (w : List A) :
    AcceptSummary accept (summary step start accept w) ↔
      w ≠ [] ∧ accept (run step start w) = true ∧
      ¬∃ l r : List A, w = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧
        accept (run step start l) = true ∧ accept (run step start r) = true := by
  by_cases h : w = []
  · subst w
    simp [summary, AcceptSummary]
  · obtain ⟨b, hb, hcuts⟩ := summary_of_nonempty step start accept w h
    rw [hb]
    change (accept (run step start w) = true ∧ ∀ s ∈ b, accept s ≠ true) ↔ _
    constructor
    · rintro ⟨ha, hn⟩
      refine ⟨h, ha, ?_⟩
      rintro ⟨l, r, e, hl, hr, hal, har⟩
      exact hn (run step start r) ((hcuts _).2 ⟨l, r, e, hl, hr, hal, rfl⟩) har
    · rintro ⟨_, ha, hn⟩
      refine ⟨ha, ?_⟩
      intro s hs hac
      obtain ⟨l, r, e, hl, hr, hal, q⟩ := (hcuts s).1 hs
      exact hn ⟨l, r, e, hl, hr, hal, q ▸ hac⟩

/-- Cardinality of all available summary states, not just reachable states. -/
theorem summary_state_count (S : Type) [DecidableEq S] [Fintype S] :
    Fintype.card (State S) = 1 + Fintype.card S * 2 ^ Fintype.card S := by
  simp [State, Nat.add_comm]

end CSC19.IrreducibleAutomaton
