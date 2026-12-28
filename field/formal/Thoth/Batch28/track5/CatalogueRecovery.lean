import Lean

namespace CSC28.CatalogueRecovery

abbrev Dict (α : Type) := List α → Prop

inductive Star (D : Dict α) : List α → Prop
  | nil : Star D []
  | step {u v : List α} : D u → Star D v → Star D (u ++ v)

private theorem entry {D : Dict α} {w} (h : D w) : Star D w := by
  simpa using Star.step h Star.nil

private theorem append {D : Dict α} {x y} (hx : Star D x) (hy : Star D y) :
    Star D (x ++ y) := by
  induction hx with
  | nil => exact hy
  | step h _ ih => simpa [List.append_assoc] using Star.step h ih

private theorem extend {D E : Dict α} (h : ∀ w, D w → Star E w) {w} (hw : Star D w) :
    Star E w := by
  induction hw with
  | nil => exact Star.nil
  | step ha _ ih => exact append (h _ ha) ih

def Atom (M : Dict α) (w : List α) : Prop :=
  M w ∧ w ≠ [] ∧ ¬ ∃ u v, u ≠ [] ∧ v ≠ [] ∧ M u ∧ M v ∧ w = u ++ v

private theorem factors {M : Dict α} {w : List α} (mem : M w) : Star (Atom M) w := by
  have go (n : Nat) : ∀ x : List α, x.length = n → M x → Star (Atom M) x := by
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      intro x lens hx
      by_cases empty : x = []
      · subst x; exact Star.nil
      by_cases atom : Atom M x
      · exact entry atom
      have split : ∃ u v, u ≠ [] ∧ v ≠ [] ∧ M u ∧ M v ∧ x = u ++ v := by
        apply Classical.byContradiction; exact fun no => atom ⟨hx,empty,no⟩
      obtain ⟨u,v,nu,nv,mu,mv,rfl⟩ := split
      have su : u.length ≠ 0 := by cases u <;> simp_all
      have sv : v.length ≠ 0 := by cases v <;> simp_all
      simp only [List.length_append] at lens
      exact append (ih u.length (by omega) u rfl mu) (ih v.length (by omega) v rfl mv)
  exact go _ w rfl mem

private theorem atomListed {M D : Dict α}
    (npos : ¬ D []) (eq : ∀ w, Star D w ↔ M w) {w} (atom : Atom M w) : D w := by
  obtain ⟨hm,hn,indiv⟩ := atom
  have h := (eq w).mpr hm
  cases h with
  | nil => exact (hn rfl).elim
  | @step u v hu hv =>
    by_cases e : v = []
    · simpa [e] using hu
    · have un : u ≠ [] := fun g => npos (g ▸ hu)
      exact (indiv ⟨u,v,un,e,(eq _).mp (entry hu),(eq _).mp hv,rfl⟩).elim

def Capped (cap : Nat) (D : Dict α) : Prop := ∀ w, D w → w ≠ [] ∧ w.length ≤ cap

/-- C039 D2/D4/D5: the exact interval of all positive bounded catalogues
    yielding the same entire old raw-word language. -/
theorem capped_catalogue_interval (cap : Nat) (old D : Dict α) :
    (Capped cap D ∧ ∀ w, Star D w ↔ Star old w) ↔
    (∀ w, Atom (Star old) w → D w) ∧
    (∀ w, D w → w ≠ [] ∧ w.length ≤ cap ∧ Star old w) := by
  constructor
  · rintro ⟨capD,eq⟩
    exact ⟨fun _ h => atomListed (fun d => (capD [] d).1 rfl) eq h,
      fun w d => ⟨(capD w d).1,(capD w d).2,(eq w).mp (entry d)⟩⟩
  · rintro ⟨low,high⟩
    refine ⟨fun w d => ⟨(high w d).1,(high w d).2.1⟩,?_⟩
    exact fun _ => ⟨extend (fun w d => (high w d).2.2),
      fun h => extend (fun w a => entry (low w a)) (factors h)⟩

/-- C039 D4 l15: among languages between the stipulated extremes,
    being obtainable by retaining available words is exactly an atom condition.
    M is already represented as the star of K, not assumed finitely generated.
    B is mandatory, U optional, and entries of either are positive words. -/
theorem attainable_intermediate_iff (B U K : Dict α)
    (pos : ¬ (B [] ∨ U [])) (incl : ∀ w, B w → Star K w) :
    (∃ D : Dict α, (∀ w, B w → D w) ∧ (∀ w, D w → B w ∨ U w) ∧
                   (∀ w, Star D w ↔ Star K w)) ↔
    ∀ w, Atom (Star K) w → B w ∨ U w := by
  constructor
  · rintro ⟨D,_,legal,eq⟩ w a
    exact legal w (atomListed (fun empty => pos (legal [] empty)) eq a)
  · intro atoms
    let D : Dict α := fun w => B w ∨ Atom (Star K) w
    refine ⟨D,fun _ hb => Or.inl hb,?_,?_⟩
    · intro w h
      exact h.elim Or.inl (atoms w)
    · intro w
      exact ⟨extend (D:=D) (fun v h => h.elim (incl v) (fun a => a.1)),
        fun h => extend (E:=D) (fun _ a => entry (Or.inr a)) (factors h)⟩

private theorem shortSplit {z : α} {u v : List α} (ne : u ≠ []) (cap : u.length ≤ 3)
    (h : u ++ v = [z,z,z,z]) : u = [z] ∨ u = [z,z] ∨ v = [z] := by
  cases u with
  | nil => exact (ne rfl).elim
  | cons a u =>
    cases u with
    | nil => simp_all
    | cons b u =>
      cases u with
      | nil => simp_all
      | cons c u =>
        cases u with
        | nil => simp_all
        | cons d u => simp at cap

/-- Current-only C039 comparator: no old dictionary, deletion event, or
    membership of specific mandatory entries is needed for this equivalence. -/
theorem capped_three_two_iff_four (D : Dict α) (cap : Capped 3 D) (z : α) :
    Star D [z,z] ↔ Star D [z,z,z,z] := by
  constructor
  · intro h; exact append h h
  · intro h
    generalize e : [z,z,z,z] = w at h
    cases h with
    | nil => cases e
    | @step u v hu hv =>
      rcases shortSplit (cap u hu).1 (cap u hu).2 e.symm with h|h|h
      · subst u; exact append (entry hu) (entry hu)
      · subst u; exact entry hu
      · subst v; exact append hv hv

private theorem shortPair {z : α} {u v : List α} (ne : u ≠ [])
    (h : u ++ v = [z,z]) : u = [z] ∨ u = [z,z] := by
  cases u with
  | nil => exact (ne rfl).elim
  | cons a u =>
    cases u with
    | nil => simp_all
    | cons b u =>
      cases u with
      | nil => simp_all
      | cons c u => simp at h

/-- When the one-letter entry was retired, C039 D4's longer answer recovers
    actual presence of the two-letter entry in this capped catalogue. -/
theorem post_four_iff_listed_pair (D : Dict α) (cap : Capped 3 D) (z : α)
    (retired : ¬ D [z]) : Star D [z,z,z,z] ↔ D [z,z] := by
  constructor
  · intro h
    have h2 := (capped_three_two_iff_four D cap z).mpr h
    generalize e : [z,z] = w at h2
    cases h2 with
    | nil => cases e
    | @step u v hu _ =>
      rcases shortPair (cap u hu).1 e.symm with e|e
      · subst u; exact (retired hu).elim
      · subst u; simpa only [← e] using hu
  · intro d; exact (capped_three_two_iff_four D cap z).mp (entry d)

/-- The two producer catalogues from the changed C038 D2 observation contract. -/
def zeroMenu (extra : Bool) : Dict Bool := fun w =>
  w = [false] ∨ (extra = true ∧ w = [false,false])

theorem same_old_membership (w : List Bool) :
    Star (zeroMenu false) w ↔ Star (zeroMenu true) w := by
  have unit : Star (zeroMenu false) [false] := entry (Or.inl rfl)
  constructor
  · exact extend (fun v h => by rcases h with e|⟨no,_⟩; exact entry (Or.inl e); cases no)
  · exact extend (fun v h => by rcases h with e|⟨_,e⟩; exact entry (Or.inl e); subst v; exact append unit unit)

/-- A token list explicitly records each literal producer decomposition.
    The constructors are precisely the one- and optionally two-zero tokens. -/
inductive Parses (extra : Bool) : List (List Bool) → List Bool → Prop
  | nil : Parses extra [] []
  | one : Parses extra t w → Parses extra ([false] :: t) (false :: w)
  | two : extra = true → Parses extra t w → Parses extra ([false,false] :: t) (false :: false :: w)

/-- Validate the stated token-decomposition grammar against the extensional
    language model, for arbitrary binary words and either producer. -/
theorem parse_iff_membership (e : Bool) (w : List Bool) :
    (∃ t, Parses e t w) ↔ Star (zeroMenu e) w := by
  constructor
  · rintro ⟨t,p⟩
    induction p with
    | nil => exact .nil
    | one _ ih => exact Star.step (u:=[false]) (Or.inl rfl) ih
    | two h _ ih => exact Star.step (u:=[false,false]) (Or.inr ⟨h,rfl⟩) ih
  · intro h
    induction h with
    | nil => exact ⟨[],.nil⟩
    | @step u v hu _ ih =>
      obtain ⟨t,p⟩ := ih
      rcases hu with rfl|⟨he,rfl⟩
      · exact ⟨_,.one p⟩
      · exact ⟨_,.two he p⟩

private theorem atEmpty {e : Bool} {t} (p : Parses e t []) : t = [] := by cases p; rfl
private theorem atOne {e : Bool} {t} (p : Parses e t [false]) : t = [[false]] := by
  cases p with | one h => rw [atEmpty h]

/-- Exhausts the full parse lists of 00 on both sides: one versus two, while
    every historical membership answer in same_old_membership agrees. -/
theorem changed_parse_lists (e : Bool) (t : List (List Bool)) :
    Parses e t [false,false] ↔
    t = [[false],[false]] ∨ (e = true ∧ t = [[false,false]]) := by
  constructor
  · intro p
    cases p with
    | one h => exact Or.inl (by rw [atOne h])
    | two he h => exact Or.inr ⟨he,by rw [atEmpty h]⟩
  · rintro (rfl|⟨he,rfl⟩)
    · exact .one (.one .nil)
    · exact .two he .nil

/-- No smaller binary input distinguishes the two sets of producer parses. -/
theorem no_shorter_parse_contrast (w : List Bool) (small : w.length < 2) (t : List (List Bool)) :
    Parses false t w ↔ Parses true t w := by
  cases w with
  | nil =>
    exact ⟨fun p => by rw [atEmpty p]; exact .nil,fun p => by rw [atEmpty p]; exact .nil⟩
  | cons b w =>
    cases w with
    | cons c w => simp at small; omega
    | nil =>
      cases b with
      | false =>
        exact ⟨fun p => by rw [atOne p]; exact .one .nil,fun p => by rw [atOne p]; exact .one .nil⟩
      | true => constructor <;> intro p <;> cases p

end CSC28.CatalogueRecovery
