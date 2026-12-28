import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice

/-! BRG-021. The old classroom label is already visible; the instructor knows
both the old label and its admissible new label. An alphabet is priced only
by its number of symbols. No reading, learning, or time costs are inferred. -/
namespace GSD29.VisibleLabelPatch

variable {O N : Type*}

/-- A symbol may be assigned separately within each row of the supplied table.
The display may be blank on unused inputs; every assigned symbol must give the
specified new label, never blank. The sender already knows the new label. -/
def Feasible (row : O → Finset N) (k : ℕ) : Prop :=
  ∃ send : (o : O) → (row o) → Fin k,
    ∃ display : O → Fin k → Option N,
      ∀ o (v : row o), display o (send o v) = some v.val

/-- An exact display forces distinct symbols for distinct labels in each row. -/
theorem forced_separation {row : O → Finset N} {k : ℕ}
    {send : (o : O) → (row o) → Fin k} {display : O → Fin k → Option N}
    (ok : ∀ o (v : row o), display o (send o v) = some v.val)
    (o : O) : Function.Injective (send o) := by
  intro a b h
  exact Subtype.ext (Option.some.inj ((ok o a).symm.trans
    ((congrArg (display o) h).trans (ok o b))))

/-- Conversely independent row-wise symbol assignments fit together because
the receiving classroom knows which row it is in. Unused codes are blank. -/
theorem feasible_iff_every_row_fits (row : O → Finset N) (k : ℕ) :
    Feasible row k ↔ ∀ o, (row o).card ≤ k := by
  classical
  constructor
  · rintro ⟨send, display, ok⟩ o
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      (Fintype.card_le_of_injective (send o) (forced_separation ok o))
  · intro h
    have fit (o : O) : Nonempty ((row o) ↪ Fin k) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h o)
    let send (o : O) : (row o) ↪ Fin k := Classical.choice (fit o)
    let display (o : O) (c : Fin k) : Option N :=
      if h : ∃ v : row o, send o v = c then some (Classical.choose h).val else none
    refine ⟨fun o => send o, display, ?_⟩
    intro o v
    have p : ∃ w : row o, send o w = send o v := ⟨v, rfl⟩
    dsimp only [display]
    rw [dif_pos p]
    exact congrArg (fun w : row o => some w.val)
      ((send o).injective (Classical.choose_spec p))

/-- If the display type is inhabited, an ordinary total decoder is equivalent:
arbitrary defaults on unassigned codes make no difference to exactness. -/
theorem ordinary_display_iff [Nonempty N] (row : O → Finset N) (k : ℕ) :
    (∃ send : (o : O) → (row o) → Fin k, ∃ display : O → Fin k → N,
      ∀ o (v : row o), display o (send o v) = v.val) ↔ Feasible row k := by
  constructor
  · rintro ⟨send, display, ok⟩
    exact ⟨send, fun o c => some (display o c), fun o v => congrArg some (ok o v)⟩
  · rintro ⟨send, display, ok⟩
    refine ⟨send, fun o c => (display o c).getD (Classical.choice inferInstance), ?_⟩
    intro o v
    simp only [ok, Option.getD_some]

/-- The supremum is zero when every row is empty, including an empty table. -/
def maxDegree [Fintype O] (row : O → Finset N) : ℕ :=
  Finset.univ.sup (fun o => (row o).card)

/-- On a finite old-label set, the explicit least alphabet is the largest
old-side degree, with the empty maximum equal to zero. -/
theorem least_alphabet [Fintype O] (row : O → Finset N) :
    Feasible row (maxDegree row) ∧ ∀ k, Feasible row k → maxDegree row ≤ k := by
  constructor
  · apply (feasible_iff_every_row_fits _ _).2
    intro o
    exact Finset.le_sup (s := Finset.univ) (f := fun x => (row x).card) (Finset.mem_univ o)
  · intro k h
    exact Finset.sup_le (fun o _ => (feasible_iff_every_row_fits row k).1 h o)

/-- The same symbol can serve any number of deterministic rows, even when
their displayed new labels differ. This is not the sum of their row prices. -/
theorem singleton_rows_share_one_symbol (next : O → N) :
    Feasible (fun o => {next o}) 1 := by
  apply (feasible_iff_every_row_fits _ _).2
  intro o
  simp

/-- Knowing the alphabet bound is not acquiring the new label: a sender
that sees ONLY the old label cannot distinguish alternatives in the same row,
regardless of its alphabet size. -/
theorem old_only_impossible {row : O → Finset N} {o : O}
    (a b : row o) (distinct : a ≠ b) {M : Type*}
    (send : O → M) (display : O → M → Option N) :
    ¬ (∀ p (v : row p), display p (send p) = some v.val) := by
  intro ok
  exact distinct (Subtype.ext (Option.some.inj ((ok o a).symm.trans (ok o b))))

end GSD29.VisibleLabelPatch
