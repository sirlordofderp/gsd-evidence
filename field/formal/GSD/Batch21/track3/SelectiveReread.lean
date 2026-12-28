import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

namespace GSD.B21.SelectiveReread

/-- The old and the new means are in [0,1]; the bridge has two separately
supplied error budgets. No source drift is estimated from observations here. -/
def Reach (m r d x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ |u - m| ≤ r ∧ |x - u| ≤ d

theorem reach_iff (m r d x : ℝ) (hm : 0 ≤ m) (hM : m ≤ 1) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    Reach m r d x ↔ max 0 (m-r-d) ≤ x ∧ x ≤ min 1 (m+r+d) := by
  constructor
  · rintro ⟨hx, hX, u, _, _, hu, hv⟩
    rcases abs_le.mp hu with ⟨ha,hb⟩
    rcases abs_le.mp hv with ⟨hc,he⟩
    exact ⟨max_le hx (by linarith), le_min hX (by linarith)⟩
  · rintro ⟨hL,hU⟩
    rcases max_le_iff.mp hL with ⟨hx,hl⟩
    rcases le_min_iff.mp hU with ⟨hX,hh⟩
    refine ⟨hx,hX,?_⟩
    by_cases h : x < m - r
    · exact ⟨m-r, by linarith, by linarith, abs_le.mpr ⟨by linarith,by linarith⟩,
              abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · by_cases k : m + r < x
      · exact ⟨m+r,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,
              abs_le.mpr ⟨by linarith,by linarith⟩⟩
      · exact ⟨x,hx,hX,abs_le.mpr ⟨by linarith,by linarith⟩,
              abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem interval_cert_iff (l h p τ : ℝ) (hlh : l ≤ h) :
    (∀ x : ℝ, l ≤ x → x ≤ h → |p-x| ≤ τ) ↔ max |p-l| |p-h| ≤ τ := by
  constructor
  · intro H; exact max_le (H l le_rfl hlh) (H h hlh le_rfl)
  · intro H x hl hx
    rcases max_le_iff.mp H with ⟨hlp,hhp⟩
    rcases abs_le.mp hlp with ⟨_,hu⟩
    rcases abs_le.mp hhp with ⟨hd,_⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {I A : Type*}
def Feasible (D : I → A → Prop) (x : I → A) : Prop := ∀ i, D i (x i)
def Serve (P : I → A → Prop) (x : I → A) : Prop := ∀ i, P i (x i)
def Ambiguous (D P : I → A → Prop) (i : I) : Prop :=
  (∃ a, D i a ∧ P i a) ∧ (∃ b, D i b ∧ ¬ P i b)
def DeterminesAt (D P : I → A → Prop) (q : Set I) (x : I → A) : Prop :=
  ∀ y, Feasible D y → (∀ i ∈ q, y i = x i) → (Serve P y ↔ Serve P x)

/-- With an exact coordinate read, ambiguous coordinates alone have to be
read; wholly failing coordinates force rejection even before any read. -/
theorem selective_iff (D P : I → A → Prop) (x : I → A) (hx : Feasible D x) :
    Serve P x ↔ (∀ i, ∃ a, D i a ∧ P i a) ∧ (∀ i, Ambiguous D P i → P i (x i)) := by
  constructor
  · intro h
    exact ⟨fun i => ⟨x i, hx i, h i⟩, fun i _ => h i⟩
  · rintro ⟨possible,readOK⟩ i
    by_contra hn
    exact hn (readOK i ⟨possible i, x i, hx i, hn⟩)

theorem ambiguous_determines (D P : I → A → Prop) (x : I → A) (hx : Feasible D x) :
    DeterminesAt D P {i | Ambiguous D P i} x := by
  intro y hy h
  rw [selective_iff D P y hy, selective_iff D P x hx]
  constructor
  · rintro ⟨a,b⟩; exact ⟨a,fun i hi => h i hi ▸ b i hi⟩
  · rintro ⟨a,b⟩; exact ⟨a,fun i hi => (h i hi).symm ▸ b i hi⟩

/-- Alter one unqueried coordinate and leave all other responses fixed. -/
theorem all_safe_forces (D P : I → A → Prop) (x : I → A) (q : Set I)
    (hx : Feasible D x) (hs : Serve P x) (hq : DeterminesAt D P q x) :
    {i | Ambiguous D P i} ⊆ q := by
  classical
  intro i h
  change Ambiguous D P i at h
  rcases h.2 with ⟨bad,hd,hb⟩
  by_contra hmiss
  let y : I → A := fun j => if j=i then bad else x j
  have hy : Feasible D y := by
    intro j; by_cases e : j=i
    · subst j; simpa [y] using hd
    · simpa [y,e] using hx j
  have transcript : ∀ j ∈ q, y j = x j := by
    intro j hj; have e : j ≠ i := fun e => hmiss (e ▸ hj)
    simp [y,e]
  have hsafe := (hq y hy transcript).mpr hs i
  exact hb (by simpa [y] using hsafe)

/-- Every all-safe certificate uses at least as many distinct coordinates
as the ambiguity set; the ambiguity set itself suffices by the previous theorem. -/
theorem finite_read_lower [Fintype I] [DecidableEq I] (D P : I → A → Prop)
    [DecidablePred (Ambiguous D P)] (x : I → A) (q : Finset I)
    (hx : Feasible D x) (hs : Serve P x) (hq : DeterminesAt D P (q : Set I) x) :
    (Finset.univ.filter (Ambiguous D P)).card ≤ q.card := by
  apply Finset.card_le_card
  intro i hi
  exact all_safe_forces D P x (q : Set I) hx hs hq (Finset.mem_filter.mp hi).2

/-- A well-founded deterministic coordinate-read tree. Each run halts, but
the choice of the next coordinate may depend on prior exact replies. -/
inductive ReadTree (I A : Type*) where
  | stop (accept : Bool)
  | read (i : I) (next : A → ReadTree I A)

def verdict (x : I → A) : ReadTree I A → Bool
  | .stop b => b
  | .read i f => verdict x (f (x i))

def seen (x : I → A) : ReadTree I A → List I
  | .stop _ => []
  | .read i f => i :: seen x (f (x i))

theorem same_transcript (x y : I → A) (t : ReadTree I A)
    (h : ∀ i ∈ seen x t, y i = x i) : verdict y t = verdict x t := by
  induction t with
  | stop b => rfl
  | read i f ih =>
    have head := h i (by simp [seen])
    simp only [verdict,head]
    apply ih
    intro j hj
    exact h j (by simp [seen,hj])

theorem adaptive_read_lower [Fintype I] [DecidableEq I] (D P : I → A → Prop)
    [DecidablePred (Ambiguous D P)] (t : ReadTree I A)
    (ok : ∀ y, Feasible D y → (verdict y t = true ↔ Serve P y))
    (x : I → A) (hx : Feasible D x) (hs : Serve P x) :
    (Finset.univ.filter (Ambiguous D P)).card ≤ (seen x t).toFinset.card := by
  apply finite_read_lower D P x _ hx hs
  intro y hy agree
  have h := same_transcript x y t (fun i hi => agree i (List.mem_toFinset.mpr hi))
  rw [← ok y hy, ← ok x hx, h]

end GSD.B21.SelectiveReread
