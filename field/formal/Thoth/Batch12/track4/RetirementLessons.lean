import Lean
-- C039 D4: independent optional entries after an exact authorized retirement.
-- A "positive lesson" is membership, not a claim the word was catalogued.
namespace CSC12.RetirementLessons
variable {A : Type}
abbrev Lang (A : Type) := List A → Prop
inductive Generated (d : Lang A) : Lang A where
  | empty : Generated d []
  | term {x} : d x → Generated d x
  | join {x y} : Generated d x → Generated d y → Generated d (x ++ y)

private theorem liftTo {d e : Lang A} (h : ∀ w, d w → Generated e w)
    {w} (v : Generated d w) : Generated e w := by
  induction v with
  | empty => exact .empty
  | term t => exact h _ t
  | join _ _ hx hy => exact .join hx hy

def World (base allowed pos neg d : Lang A) : Prop :=
  (∀ w, base w → d w) ∧ (∀ w, d w → allowed w) ∧
  (∀ w, pos w → Generated d w) ∧ (∀ w, neg w → ¬ Generated d w)

def Lower (base pos : Lang A) : Lang A := fun w => base w ∨ pos w

theorem lower_sound {base allowed pos neg d : Lang A} (h : World base allowed pos neg d)
    {w} (hw : Generated (Lower base pos) w) : Generated d w :=
  liftTo (fun y t => t.elim (fun b => Generated.term (h.1 y b)) (h.2.2.1 y)) hw

theorem feasible_iff {base allowed pos neg : Lang A}
    (hb : ∀ w, base w → allowed w) (hp : ∀ w, pos w → allowed w) :
    (∃ d, World base allowed pos neg d) ↔
    (∀ w, neg w → ¬ Generated (Lower base pos) w) := by
  constructor
  · rintro ⟨d, hd⟩ w n p
    exact hd.2.2.2 w n (lower_sound hd p)
  · intro h
    exact ⟨Lower base pos, fun _ b => Or.inl b, fun w t => t.elim (hb w) (hp w),
      fun _ p => Generated.term (Or.inr p), h⟩

theorem forced_negative_iff {base allowed pos neg : Lang A} {x : List A}
    (hb : ∀ w, base w → allowed w) (hp : ∀ w, pos w → allowed w) (hx : allowed x) :
    (∀ d, World base allowed pos neg d → ¬ Generated d x) ↔
    (∃ w, neg w ∧ Generated (Lower base (fun y => pos y ∨ y = x)) w) := by
  let posX : Lang A := fun y => pos y ∨ y = x
  have hpx : ∀ w, posX w → allowed w := by
    intro w h; rcases h with p | e
    · exact hp w p
    · exact e ▸ hx
  constructor
  · intro no
    apply Classical.byContradiction
    intro h
    have avoids : ∀ w, neg w → ¬ Generated (Lower base posX) w :=
      fun w n v => h ⟨w,n,v⟩
    obtain ⟨d, hd⟩ := (feasible_iff (pos := posX) hb hpx).2 avoids
    exact no d ⟨hd.1,hd.2.1, fun w p => hd.2.2.1 w (Or.inl p),hd.2.2.2⟩
      (hd.2.2.1 x (Or.inr rfl))
  · rintro ⟨w,n,v⟩ d hd gx
    have hw : World base allowed posX neg d := by
      refine ⟨hd.1,hd.2.1,?_,hd.2.2.2⟩
      intro y py; rcases py with p|e
      · exact hd.2.2.1 y p
      · exact e ▸ gx
    exact hd.2.2.2 w n (lower_sound hw v)

end CSC12.RetirementLessons
