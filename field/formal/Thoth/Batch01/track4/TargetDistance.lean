import Lean
/- Source: CSC-001 C041 Division 4, FOUNDATIONS.md §1.
A fixed ordered list of receipt occurrences. Equal observation functions at two
positions are still independently counted. No presumption of source authenticity.
Binary-linear measurements are a special case of the arbitrary fixed rows here. -/
namespace Thoth.C041

variable {W T : Type}
abbrev Row (W : Type) := W → Bool

/-- Each missing ID consumes an erasure; each incorrect present bit must
consume an error. Optional expenditure of a spare error on a correct bit
does not affect a bound of *at most* c. Base constructor allows unused budget. -/
inductive Sees (x : W) : List (Row W) → List (Option Bool) → Nat → Nat → Prop where
  | done (e c : Nat) : Sees x [] [] e c
  | good {rs ys e c} (r : Row W) (v : Bool) : v = r x → Sees x rs ys e c →
      Sees x (r::rs) (some v::ys) e c
  | erase {rs ys e c} (r : Row W) : Sees x rs ys e c →
      Sees x (r::rs) (none::ys) (e+1) c
  | spend {rs ys e c} (r : Row W) (b : Bool) : Sees x rs ys e c →
      Sees x (r::rs) (some b::ys) e (c+1)

def dist (x y : W) : List (Row W) → Nat
  | [] => 0
  | r :: rs => (if r x = r y then 0 else 1) + dist x y rs

theorem common_bound {x y : W} {rs : List (Row W)} {ys : List (Option Bool)}
    {e a b : Nat} (hx : Sees x rs ys e a) (hy : Sees y rs ys e b) :
    dist x y rs ≤ e + a + b := by
  induction hx generalizing b with
  | done => simp [dist]
  | good r v he _h ih =>
    cases hy with
    | good _ _ he' h' => have ht := ih h'; have same := he.symm.trans he'; simpa only [dist, if_pos same, Nat.zero_add] using ht
    | spend _ _ h' => have ht := ih h'; simp only [dist]; split <;> omega
  | erase r _h ih =>
    cases hy with
    | erase _ h' => have ht := ih h'; simp only [dist]; split <;> omega
  | spend r v _h ih =>
    cases hy with
    | good _ _ _ h' => have ht := ih h'; simp only [dist]; split <;> omega
    | spend _ _ h' => have ht := ih h'; simp only [dist]; split <;> omega

theorem common_exists (x y : W) (rs : List (Row W)) (e a b : Nat)
    (h : dist x y rs ≤ e + a + b) :
    ∃ ys, Sees x rs ys e a ∧ Sees y rs ys e b := by
  induction rs generalizing e a b with
  | nil => exact ⟨[], .done _ _, .done _ _⟩
  | cons r rs ih =>
    by_cases eq : r x = r y
    · simp [dist, eq] at h
      obtain ⟨ys,hx,hy⟩ := ih e a b h
      exact ⟨some (r x)::ys, .good _ _ rfl hx, .good _ _ eq hy⟩
    · simp [dist, eq] at h
      cases e with
      | succ e =>
        obtain ⟨ys,hx,hy⟩ := ih e a b (by omega)
        exact ⟨none::ys,.erase _ hx,.erase _ hy⟩
      | zero =>
        cases a with
        | succ a =>
          obtain ⟨ys,hx,hy⟩ := ih 0 a b (by omega)
          exact ⟨some (r y)::ys,.spend _ _ hx,.good _ _ rfl hy⟩
        | zero =>
          cases b with
          | zero => omega
          | succ b =>
            obtain ⟨ys,hx,hy⟩ := ih 0 0 b (by omega)
            exact ⟨some (r x)::ys,.good _ _ rfl hx,.spend _ _ hy⟩

/-- Exact target recovery on the allowed prior W. Decoder may be arbitrary
outside legal transcripts. Does not assert efficient decoding. -/
theorem exact_decoder_iff (rs : List (Row W)) (t : W → T) (fallback : T)
    (e c : Nat) :
    (∃ f : List (Option Bool) → T, ∀ x ys, Sees x rs ys e c → f ys = t x) ↔
    (∀ x y, t x ≠ t y → e + 2*c < dist x y rs) := by
  constructor
  · rintro ⟨f, hf⟩ x y hn
    apply Nat.lt_of_not_ge
    intro small
    obtain ⟨ys,hx,hy⟩ := common_exists x y rs e c c (by omega)
    exact hn ((hf x ys hx).symm.trans (hf y ys hy))
  · intro sep
    refine ⟨fun ys => @dite T (∃ x, Sees x rs ys e c) (Classical.propDecidable _) (fun h => t h.choose) (fun _ => fallback), ?_⟩
    intro x ys hx
    have hex : ∃ z, Sees z rs ys e c := ⟨x,hx⟩
    simp only [dif_pos hex]
    apply Classical.byContradiction
    intro bad
    have hi := sep _ _ bad
    have lo := common_bound hex.choose_spec hx
    omega

#print axioms Thoth.C041.common_bound
#print axioms Thoth.C041.common_exists
#print axioms Thoth.C041.exact_decoder_iff
end Thoth.C041
