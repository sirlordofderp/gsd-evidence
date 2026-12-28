import Lean
-- CSC-001 C032 Division 4: exact dictionary identification up to observational equivalence.
namespace Thoth.C032
abbrev Word (A : Type) := List A
abbrev Lang (A : Type) := Word A → Prop
inductive Star {A : Type} (D : Lang A) : Lang A where
  | empty : Star D []
  | one {w} : D w → Star D w
  | app {u v} : Star D u → Star D v → Star D (u ++ v)
def splits {A} (M : Lang A) (w : Word A) := ∃ u v,
    u ≠ [] ∧ v ≠ [] ∧ M u ∧ M v ∧ u ++ v = w
def atom {A} (M : Lang A) (w : Word A) := M w ∧ w ≠ [] ∧ ¬ splits M w
variable {A : Type} {D E : Lang A}
theorem star_lift (h : ∀ w, D w → Star E w) {w} (hw : Star D w) : Star E w := by
  induction hw with
  | empty => exact .empty
  | one hp => exact h _ hp
  | app _ _ i j => exact .app i j
theorem atom_in_dictionary {w} (h : atom (Star D) w) : D w := by
  obtain ⟨hm,hn,hs⟩ := h
  induction hm with
  | empty => exact False.elim (hn rfl)
  | one hp => exact hp
  | @app u v hu hv iu iv =>
    cases u with
    | nil => exact iv hn hs
    | cons a us =>
      cases v with
      | nil => simpa using iu (by simp) (by simpa using hs)
      | cons b vs => exact False.elim (hs ⟨_,_,by simp,by simp,hu,hv,rfl⟩)
theorem generated_by_atoms (w : Word A) (hw : Star D w) :
    Star (atom (Star D)) w := by
  suffices aux : ∀ n (x : Word A), x.length ≤ n → Star D x → Star (atom (Star D)) x by
    exact aux w.length w (Nat.le_refl _) hw
  intro n
  induction n with
  | zero =>
    intro x hx _
    cases x with
    | nil => exact .empty
    | cons a xs => simp at hx
  | succ n ih =>
    intro x hx hm
    by_cases h0 : x = []
    · subst x; exact .empty
    by_cases s : splits (Star D) x
    · obtain ⟨u,v,hu,hv,mu,mv,rfl⟩ := s
      have pu : 0 < u.length := by cases u <;> simp_all
      have pv : 0 < v.length := by cases v <;> simp_all
      rw [List.length_append] at hx
      exact .app (ih u (by omega) mu) (ih v (by omega) mv)
    · exact .one ⟨hm,h0,s⟩
theorem basis_exact (w : Word A) : Star (atom (Star D)) w ↔ Star D w :=
  ⟨star_lift (fun _ h => h.1), generated_by_atoms w⟩
theorem least_basis (e : ∀ w, Star E w ↔ Star D w) {w} (hw : atom (Star D) w) : E w := by
  apply atom_in_dictionary
  refine ⟨(e w).mpr hw.1,hw.2.1,?_⟩
  rintro ⟨u,v,hu,hv,mu,mv,eq⟩
  exact hw.2.2 ⟨u,v,hu,hv,(e u).mp mu,(e v).mp mv,eq⟩
-- The bounded-dictionary premise is explicit. P is within the trusted cap;
-- N may contain arbitrary words, including epsilon.
def bounded (L : Nat) (S : Lang A) :=
  ∀ w, S w → w ≠ [] ∧ w.length ≤ L
def fits (L : Nat) (P N S : Lang A) :=
  bounded L S ∧ (∀ w, P w → Star S w) ∧ (∀ w, N w → ¬Star S w)
def consistent (P N : Lang A) := ∀ w, N w → ¬Star P w
def addWord (P : Lang A) (w : Word A) : Lang A := fun v => P v ∨ v = w
theorem feasible_iff {L : Nat} {P N : Lang A} (bp : bounded L P) :
    (∃ S, fits L P N S) ↔ consistent P N := by
  constructor
  · rintro ⟨_,_,hp,hn⟩ v nv vp
    exact hn v nv (star_lift hp vp)
  · intro hc
    exact ⟨P,bp,fun _ hp => .one hp,hc⟩
theorem forced_yes_iff {L : Nat} {P N : Lang A} (bp : bounded L P) (hc : consistent P N)
    (w : Word A) : (∀ S, fits L P N S → Star S w) ↔ Star P w := by
  constructor
  · intro h
    exact h P ⟨bp,fun _ h => .one h,hc⟩
  · intro h _ hf
    exact star_lift hf.2.1 h
theorem possible_yes_iff {L : Nat} {P N : Lang A} (bp : bounded L P)
    (w : Word A) (hw : w ≠ [] ∧ w.length ≤ L) :
    (∃ S, fits L P N S ∧ Star S w) ↔ consistent (addWord P w) N := by
  constructor
  · rintro ⟨S,hf,ws⟩ v nv hv
    apply hf.2.2 v nv
    apply star_lift _ hv
    intro u hu
    cases hu with
    | inl pu => exact hf.2.1 u pu
    | inr eq => exact eq.symm ▸ ws
  · intro hc
    refine ⟨addWord P w,⟨?_,fun _ pu => .one (Or.inl pu),hc⟩,.one (Or.inr rfl)⟩
    intro u hu
    cases hu with
    | inl pu => exact bp _ pu
    | inr eq => exact eq.symm ▸ hw
end Thoth.C032
