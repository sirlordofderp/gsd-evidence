import Mathlib.Data.Fintype.Card

namespace GSD5.Stem74

variable {X R Y : Type} [Nonempty Y]
variable (feas : X → R → Prop) (q : X → R → Y)

def Blind (k : Nat) : Prop :=
  ∃ (color : X → Fin k) (dec : R → Fin k → Y),
    ∀ x r, feas x r → dec r (color x) = q x r

def Conflict (x y : X) : Prop := ∃ r, feas x r ∧ feas y r ∧ q x r ≠ q y r

theorem blind_iff_coloring (k : Nat) : Blind feas q k ↔
    ∃ c : X → Fin k, ∀ x y, Conflict feas q x y → c x ≠ c y := by
  classical
  constructor
  · rintro ⟨c,d,s⟩
    refine ⟨c,?_⟩
    rintro x y ⟨r,hx,hy,ne⟩ eq
    exact ne ((s x r hx).symm.trans (by rw [eq, s y r hy]))
  · rintro ⟨c,hc⟩
    let P := fun r i x => feas x r ∧ c x = i
    let d := fun r i => if h : ∃ x, P r i x then q (Classical.choose h) r else Classical.arbitrary Y
    refine ⟨c,d,?_⟩
    intro x r h
    have ex : ∃ z, P r (c x) z := ⟨x,h,rfl⟩
    have w := Classical.choose_spec ex
    change (if h' : ∃ z, P r (c x) z then _ else _) = _
    rw [dif_pos ex]
    by_contra ne
    exact hc _ x ⟨r,w.1,h,ne⟩ w.2

/-- A record is requested only for a feasible (source,context) pair. -/
def Informed (k : Nat) : Prop :=
  ∃ (enc : (r : R) → {x // feas x r} → Fin k) (dec : R → Fin k → Y),
    ∀ r x, dec r (enc r x) = q x.val r

def Values (r : R) := {y : Y // ∃ x, feas x r ∧ q x r = y}

theorem informed_iff_injections (k : Nat) : Informed feas q k ↔
    ∀ r, Nonempty (Values feas q r ↪ Fin k) := by
  classical
  constructor
  · rintro ⟨e,d,h⟩ r
    let w := fun y : Values feas q r => Classical.choose y.property
    have hs (y : Values feas q r) : feas (w y) r ∧ q (w y) r = y.val := Classical.choose_spec y.property
    let tag := fun y : Values feas q r => e r ⟨w y,(hs y).1⟩
    have hd (y : Values feas q r) : d r (tag y) = y.val := (h r _).trans (hs y).2
    exact ⟨⟨tag,fun a b eq => Subtype.ext <| (hd a).symm.trans ((congrArg (d r) eq).trans (hd b))⟩⟩
  · intro hi
    let t := fun r => Classical.choice (hi r)
    let e := fun r (x : {x // feas x r}) => t r ⟨q x.val r,x.val,x.property,rfl⟩
    let d := fun r i => if h : ∃ y, t r y = i then (Classical.choose h).val else Classical.arbitrary Y
    refine ⟨e,d,?_⟩
    intro r x
    let v : Values feas q r := ⟨q x.val r,x.val,x.property,rfl⟩
    have ex : ∃ y, t r y = e r x := ⟨v,rfl⟩
    change (if h : ∃ y, t r y = e r x then _ else _) = _
    rw [dif_pos ex]
    exact congrArg Subtype.val ((t r).injective (Classical.choose_spec ex) : Classical.choose ex = v)

/-- All budgets: the smallest admissible informed alphabet size is the maximum
    of the cardinalities across contexts (zero when there are no contexts). -/
theorem informed_iff_card (k : Nat) [∀ r, Fintype (Values feas q r)] :
    Informed feas q k ↔ ∀ r, Fintype.card (Values feas q r) ≤ k := by
  rw [informed_iff_injections]
  simp only [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]

/-- Record given by endpoint pair (ordered duplicates of an undirected edge are harmless). -/
abbrev Edge (n : Nat) := {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2}

def ends {n : Nat} (x : Fin (n+2)) (r : Edge n) : Prop := x = r.val.1 ∨ x = r.val.2

theorem clique_blind (n k : Nat) :
    Blind (@ends n) (fun x _ => x) k ↔ n+2 ≤ k := by
  rw [blind_iff_coloring]
  constructor
  · rintro ⟨c,h⟩
    have inj : Function.Injective c := by
      intro x y eq
      by_contra ne
      let r : Edge n := ⟨(x,y),ne⟩
      exact h x y ⟨r,Or.inl rfl,Or.inr rfl,ne⟩ eq
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c inj
  · intro hn
    refine ⟨fun x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt hn⟩, ?_⟩
    rintro x y ⟨_,_,_,ne⟩ eq
    exact ne (Fin.ext (congrArg (fun t : Fin k => t.val) eq))

theorem clique_informed_two (n : Nat) : Informed (@ends n) (fun x _ => x) 2 := by
  refine ⟨fun r x => if x.val = r.val.1 then 0 else 1,
          fun r i => if i = 0 then r.val.1 else r.val.2, ?_⟩
  intro r x
  rcases x.property with hx | hx
  · simp [hx]
  · have ne : x.val ≠ r.val.1 := fun eq => r.property (eq.symm.trans hx)
    simp [ne,hx.symm]

theorem clique_informed_not_one (n : Nat) : ¬ Informed (@ends n) (fun x _ => x) 1 := by
  rintro ⟨e,d,h⟩
  let a : Fin (n+2) := ⟨0,by omega⟩
  let b : Fin (n+2) := ⟨1,by omega⟩
  have ne : a ≠ b := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  let r : Edge n := ⟨(a,b), ne⟩
  let x : {z // ends z r} := ⟨a,Or.inl rfl⟩
  let y : {z // ends z r} := ⟨b,Or.inr rfl⟩
  have eq : e r x = e r y := Subsingleton.elim _ _
  exact ne ((h r x).symm.trans ((congrArg (d r) eq).trans (h r y)))

end GSD5.Stem74
#print axioms GSD5.Stem74.blind_iff_coloring
#print axioms GSD5.Stem74.informed_iff_injections
#print axioms GSD5.Stem74.informed_iff_card
#print axioms GSD5.Stem74.clique_blind
#print axioms GSD5.Stem74.clique_informed_two
#print axioms GSD5.Stem74.clique_informed_not_one
