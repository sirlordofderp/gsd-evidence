import Lean

/-! Target-resolved predecessor rows and probes. Each mask is a subset of the
same n ordered starts. Scores count starts in both masks. A physically present
row (e.g. the virtual idle row) is required even for the empty probe. -/
namespace GSD20.PredecessorAntichain

inductive Mask : Nat → Type
  | nil : Mask 0
  | cons {n : Nat} : Bool → Mask n → Mask (n+1)
  deriving DecidableEq

def card : Mask n → Nat
  | .nil => 0
  | .cons b r => (if b then 1 else 0) + card r

def inside : Mask n → Mask n → Prop
  | .nil, .nil => True
  | .cons a s, .cons b t => (a = true → b = true) ∧ inside s t

def hits : Mask n → Mask n → Nat
  | .nil, .nil => 0
  | .cons a s, .cons b t => (if a && b then 1 else 0) + hits s t

private theorem inc_refl (s : Mask n) : inside s s := by
  induction s with
  | nil => trivial
  | cons b t ih => exact ⟨id, ih⟩

private theorem inc_trans {s t u : Mask n} (h : inside s t) (k : inside t u) : inside s u := by
  induction s with
  | nil => cases t; cases u; trivial
  | cons a s ih =>
    cases t with
    | cons b t =>
      cases u with
      | cons c u => exact ⟨fun h' => k.1 (h.1 h'), ih h.2 k.2⟩

private theorem inc_antisymm {s t : Mask n} (h : inside s t) (k : inside t s) : s = t := by
  induction s with
  | nil => cases t; rfl
  | cons a s ih =>
    cases t with
    | cons b t =>
      have hab : a = b := by
        cases a <;> cases b <;> simp_all [inside]
      rw [hab, ih h.2 k.2]

private theorem hits_le (s t : Mask n) : hits s t ≤ card s := by
  induction s with
  | nil => cases t; exact Nat.le_refl _
  | cons a s ih =>
    cases t with
    | cons b t =>
      have h := ih t
      cases a <;> cases b <;> simp [hits, card] <;> omega

private theorem hits_iff (s t : Mask n) : hits s t = card s ↔ inside s t := by
  induction s with
  | nil => cases t; simp [hits, card, inside]
  | cons a s ih =>
    cases t with
    | cons b t =>
      have h := ih t
      have hle := hits_le s t
      cases a <;> cases b <;> simp [hits, card, inside, Nat.add_left_cancel_iff, h] <;> omega

/-- Maximum indicator-probe score among the rows at one target. -/
def value (s : Mask n) : List (Mask n) → Nat
  | [] => 0
  | r :: rs => max (hits s r) (value s rs)

private theorem value_le (s : Mask n) (rows : List (Mask n)) : value s rows ≤ card s := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons r rs ih => exact Nat.max_le.mpr ⟨hits_le s r, ih⟩

private theorem hits_le_value {t : Mask n} (s : Mask n) {rows : List (Mask n)}
    (ht : t ∈ rows) : hits s t ≤ value s rows := by
  induction rows with
  | nil => cases ht
  | cons r rs ih =>
    cases ht with
    | head => exact Nat.le_max_left _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem value_hit (s r : Mask n) (rs : List (Mask n)) :
    ∃ t ∈ r :: rs, value s (r :: rs) = hits s t := by
  induction rs generalizing r with
  | nil => exact ⟨r, .head _, by simp [value]⟩
  | cons b bs ih =>
    by_cases h : hits s r ≤ value s (b :: bs)
    · obtain ⟨t, ht, he⟩ := ih b
      exact ⟨t, .tail _ ht, (Nat.max_eq_right h).trans he⟩
    · exact ⟨r, .head _, Nat.max_eq_left (by omega)⟩

/-- Indicator probing gives the size of a proposed set iff some actual row contains it. -/
theorem probe_eq_card_iff (s first : Mask n) (rest : List (Mask n)) :
    value s (first :: rest) = card s ↔ ∃ r ∈ first :: rest, inside s r := by
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := value_hit s first rest
    exact ⟨r, hr, (hits_iff s r).mp (he.symm.trans h)⟩
  · rintro ⟨r, hr, hsr⟩
    exact Nat.le_antisymm (value_le _ _) ((hits_iff _ _).mpr hsr ▸ hits_le_value s hr)

def maximalRow (rows : List (Mask n)) (s : Mask n) :=
  s ∈ rows ∧ ∀ r ∈ rows, inside s r → r = s

def maximalSuccess (rows : List (Mask n)) (s : Mask n) :=
  value s rows = card s ∧ ∀ t, inside s t → value t rows = card t → t = s

/-- At a fixed target, the maximal successful indicator masks are precisely
the maximal actual predecessor masks, not the full list of actions. -/
theorem maximal_success_iff (first : Mask n) (rest : List (Mask n)) (s : Mask n) :
    maximalSuccess (first :: rest) s ↔ maximalRow (first :: rest) s := by
  constructor
  · rintro ⟨hs, hm⟩
    obtain ⟨r, hr, hsr⟩ := (probe_eq_card_iff _ _ _).mp hs
    have self : ∀ r ∈ first :: rest, value r (first :: rest) = card r :=
      fun r hr => (probe_eq_card_iff _ _ _).mpr ⟨r, hr, inc_refl r⟩
    have hrs := hm r hsr (self r hr)
    exact ⟨hrs ▸ hr, fun t ht hst => hm t hst (self t ht)⟩
  · rintro ⟨hs, hm⟩
    refine ⟨(probe_eq_card_iff _ _ _).mpr ⟨s, hs, inc_refl s⟩, ?_⟩
    intro t hst ht
    obtain ⟨r, hr, htr⟩ := (probe_eq_card_iff _ _ _).mp ht
    exact inc_antisymm ((hm r hr (inc_trans hst htr)) ▸ htr) hst

/-- Agreement on every exact indicator probe at this target forces
agreement of its predecessor antichain, even with duplicates or redundant rows. -/
theorem antichain_identified (a b : Mask n) (as bs : List (Mask n))
    (h : ∀ s, value s (a :: as) = value s (b :: bs)) (t : Mask n) :
    maximalRow (a :: as) t ↔ maximalRow (b :: bs) t := by
  rw [← maximal_success_iff, ← maximal_success_iff]
  simp only [maximalSuccess, h]


private theorem card_le_n (s : Mask n) : card s ≤ n := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons b t ih => cases b <;> simp [card] <;> omega

private theorem inc_same_or_lt {s t : Mask n} (h : inside s t) : s = t ∨ card s < card t := by
  induction s with
  | nil => cases t; exact Or.inl rfl
  | cons a s ih =>
    cases t with
    | cons b t =>
      have hab := h.1
      rcases ih h.2 with he | hlt
      · subst t
        cases a <;> cases b <;> simp_all [card] <;> omega
      · right
        cases a <;> cases b <;> simp_all [card] <;> omega

private theorem member_le_maximal (rows : List (Mask n)) (r : Mask n) (hr : r ∈ rows) :
    ∃ s, maximalRow rows s ∧ inside r s := by
  by_cases hm : maximalRow rows r
  · exact ⟨r, hm, inc_refl r⟩
  · have hy : ∃ t ∈ rows, inside r t ∧ t ≠ r := by
      apply Classical.byContradiction
      intro hneg
      exact hm ⟨hr, fun t ht hrt => Classical.byContradiction fun hne =>
        hneg ⟨t, ht, hrt, hne⟩⟩
    obtain ⟨t, ht, hrt, hne⟩ := hy
    have _hlt := (inc_same_or_lt hrt).resolve_left (Ne.symm hne)
    have _htn := card_le_n t
    obtain ⟨s, hs, hts⟩ := member_le_maximal rows t ht
    exact ⟨s, hs, inc_trans hrt hts⟩
termination_by n - card r
decreasing_by simp_wf; omega

/-- A nonnegative integer amount stored at each start. -/
inductive Weights : Nat → Type
  | nil : Weights 0
  | cons {n : Nat} : Nat → Weights n → Weights (n+1)

def mass : Weights n → Mask n → Nat
  | .nil, .nil => 0
  | .cons w v, .cons b r => (if b then w else 0) + mass v r

private theorem mass_mono (w : Weights n) {s t : Mask n} (h : inside s t) :
    mass w s ≤ mass w t := by
  induction w with
  | nil => cases s; cases t; exact Nat.le_refl _
  | cons v w ih =>
    cases s with
    | cons a s =>
      cases t with
      | cons b t =>
        have htail := ih h.2
        have hhead := h.1
        cases a <;> cases b <;> simp_all [mass] <;> omega

def weightedValue (w : Weights n) : List (Mask n) → Nat
  | [] => 0
  | r :: rs => max (mass w r) (weightedValue w rs)

private theorem mass_le_weighted {r : Mask n} (w : Weights n) {rows : List (Mask n)}
    (hr : r ∈ rows) : mass w r ≤ weightedValue w rows := by
  induction rows with
  | nil => cases hr
  | cons t ts ih =>
    cases hr with
    | head => exact Nat.le_max_left _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem weighted_hit (w : Weights n) (r : Mask n) (rs : List (Mask n)) :
    ∃ s ∈ r :: rs, weightedValue w (r :: rs) = mass w s := by
  induction rs generalizing r with
  | nil => exact ⟨r, .head _, by simp [weightedValue]⟩
  | cons b bs ih =>
    by_cases h : mass w r ≤ weightedValue w (b :: bs)
    · obtain ⟨s, hs, he⟩ := ih b
      exact ⟨s, .tail _ hs, (Nat.max_eq_right h).trans he⟩
    · exact ⟨r, .head _, Nat.max_eq_left (by omega)⟩

/-- For nonnegative integer weights the maximum is attained by a maximal row. -/
theorem weighted_maximal_attainment (w : Weights n) (first : Mask n) (rest : List (Mask n)) :
    ∃ s, maximalRow (first :: rest) s ∧ weightedValue w (first :: rest) = mass w s := by
  obtain ⟨r, hr, he⟩ := weighted_hit w first rest
  obtain ⟨s, hs, hrs⟩ := member_le_maximal _ _ hr
  exact ⟨s, hs, Nat.le_antisymm (he ▸ mass_mono w hrs) (mass_le_weighted w hs.1)⟩

/-- Thus identical antichains give identical full integer-weight readouts at this target. -/
theorem weighted_eq_of_same_antichain (a b : Mask n) (as bs : List (Mask n))
    (h : ∀ s, maximalRow (a :: as) s ↔ maximalRow (b :: bs) s) (w : Weights n) :
    weightedValue w (a :: as) = weightedValue w (b :: bs) := by
  obtain ⟨r, hr, er⟩ := weighted_maximal_attainment w a as
  obtain ⟨s, hs, es⟩ := weighted_maximal_attainment w b bs
  exact Nat.le_antisymm (er ▸ mass_le_weighted w ((h r).mp hr).1)
    (es ▸ mass_le_weighted w ((h s).mpr hs).1)


def indicator : Mask n → Weights n
  | .nil => .nil
  | .cons b r => .cons (if b then 1 else 0) (indicator r)

private theorem mass_indicator (s t : Mask n) : mass (indicator s) t = hits s t := by
  induction s with
  | nil => cases t; rfl
  | cons a s ih =>
    cases t with
    | cons b t => cases a <;> cases b <;> simp [indicator, mass, hits, ih]

private theorem weighted_indicator (s : Mask n) (rows : List (Mask n)) :
    weightedValue (indicator s) rows = value s rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [weightedValue, value, mass_indicator, ih]

/-- A row operator for all nonnegative integer input vectors identifies exactly
its maximal predecessor sets. The inverse uses only zero-one input vectors. -/
theorem operator_eq_iff_same_antichain (a b : Mask n) (as bs : List (Mask n)) :
    (∀ w, weightedValue w (a :: as) = weightedValue w (b :: bs)) ↔
      ∀ s, maximalRow (a :: as) s ↔ maximalRow (b :: bs) s := by
  constructor
  · intro h
    apply antichain_identified
    intro s
    simpa only [weighted_indicator] using h (indicator s)
  · exact weighted_eq_of_same_antichain a b as bs

end GSD20.PredecessorAntichain
