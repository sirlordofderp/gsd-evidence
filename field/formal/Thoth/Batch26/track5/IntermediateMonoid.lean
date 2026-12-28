import Init.Data.List.Lemmas
import Init.Omega

namespace CSC26.IntermediateMonoid

abbrev Word := List Bool
abbrev z : Word := [false]
abbrev ten : Word := [true,false]
abbrev two : Word := [false,false]
abbrev four : Word := [false,false,false,false]

/-- The old dictionary star, spelled inductively by prepending one of its
    two displayed generators. -/
inductive Old : Word → Prop
  | empty : Old []
  | zero {v} : Old v → Old (false::v)
  | oneZero {v} : Old v → Old (true::false::v)

private theorem old_single {a : Bool} (g : Old [a]) : a=false := by cases g; rfl

/-- These are all, not merely examples, of the eligible pre-edit words. -/
theorem old_short_choices (w : Word) :
    (Old w ∧ w ≠ [] ∧ w.length ≤ 2) ↔ w=z ∨ w=ten ∨ w=two := by
  constructor
  · rintro ⟨old, nonempty, len⟩
    cases old with
    | empty => contradiction
    | @zero v hv =>
      cases v with
      | nil => exact Or.inl rfl
      | cons a rest =>
        cases rest with
        | nil => rw [old_single hv]; exact Or.inr (Or.inr rfl)
        | cons b rest => simp only [List.length_cons] at len; omega
    | @oneZero v hv =>
      cases v with
      | nil => exact Or.inr (Or.inl rfl)
      | cons a rest => simp only [List.length_cons] at len; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨.zero .empty, by decide, by decide⟩
    · exact ⟨.oneZero .empty, by decide, by decide⟩
    · exact ⟨.zero (.zero .empty), by decide, by decide⟩

inductive Gen (D : Word → Prop) : Word → Prop
  | empty : Gen D []
  | prepend {u v} : D u → Gen D v → Gen D (u++v)

private theorem join {D : Word → Prop} {x y : Word} (a : Gen D x) (b : Gen D y) :
    Gen D (x++y) := by
  induction a with
  | empty => exact b
  | prepend hd _ ih => simpa [List.append_assoc] using (Gen.prepend hd ih)

private theorem fromToken {D : Word → Prop} {u : Word} (h : D u) : Gen D u := by
  simpa using (Gen.prepend h Gen.empty)

private theorem substitute {D E : Word → Prop} (h : ∀ x, D x → Gen E x)
    {w : Word} (g : Gen D w) : Gen E w := by
  induction g with
  | empty => exact .empty
  | prepend hx _ ih => exact join (h _ hx) ih

private theorem uncons {D : Word → Prop} {w : Word} (g : Gen D w) :
    w=[] ∨ ∃ u v, D u ∧ Gen D v ∧ w=u++v := by
  cases g with
  | empty => exact Or.inl rfl
  | prepend h v => exact Or.inr ⟨_,_,h,v,rfl⟩

def small (x : Word) := x = ten
def middle (x : Word) := x = ten ∨ x = four
def large (x : Word) := x = ten ∨ x = two

theorem middle_strictly_above :
    (∀ w, Gen small w → Gen middle w) ∧ (Gen middle four ∧ ¬Gen small four) := by
  constructor
  · exact fun _ => substitute (fun _ h => fromToken (Or.inl h : middle _))
  · refine ⟨fromToken (Or.inr rfl : middle four), ?_⟩
    intro g
    rcases uncons g with h | ⟨u,v,hu,_,e⟩
    · contradiction
    · change u=ten at hu
      subst u
      simp [four,ten] at e

theorem middle_strictly_below :
    (∀ w, Gen middle w → Gen large w) ∧ (Gen large two ∧ ¬Gen middle two) := by
  constructor
  · intro _ g
    apply substitute _ g
    intro x hx
    rcases hx with rfl | rfl
    · exact fromToken (Or.inl rfl : large ten)
    · have twoOK : Gen large two := fromToken (Or.inr rfl : large two)
      exact join twoOK twoOK
  · refine ⟨fromToken (Or.inr rfl : large two), ?_⟩
    intro g
    rcases uncons g with h | ⟨u,v,hu,_,e⟩
    · contradiction
    · rcases hu with rfl | rfl <;> simp [two,ten,four] at e

/-- Every allowed post-retirement menu contains 10 and can contain only
    other old words of length at most two distinct from the retired 0. -/
def Eligible (D : Word → Prop) :=
  D ten ∧ ∀ w, D w → Old w ∧ w≠[] ∧ w.length≤2 ∧ w≠z

theorem both_endpoints_permitted : Eligible small ∧ Eligible large := by
  have h₁ : Old ten ∧ ten≠[] ∧ ten.length≤2 ∧ ten≠z :=
    ⟨.oneZero .empty, by decide, by decide, by decide⟩
  have h₂ : Old two ∧ two≠[] ∧ two.length≤2 ∧ two≠z :=
    ⟨.zero (.zero .empty), by decide, by decide, by decide⟩
  constructor
  · exact ⟨rfl,fun w e => by change w=ten at e; subst w; exact h₁⟩
  · refine ⟨Or.inl rfl,?_⟩
    rintro w (rfl|rfl)
    · exact h₁
    · exact h₂

theorem exact_post_alternatives (D : Word → Prop) (ok : Eligible D) :
    (∀ w, D w ↔ small w) ∨ (∀ w, D w ↔ large w) := by
  have bound (w) (h : D w) : w=ten ∨ w=two := by
    obtain ⟨o,n,l,notZ⟩ := ok.2 w h
    rcases (old_short_choices w).1 ⟨o,n,l⟩ with e|e|e
    · exact False.elim (notZ e)
    · exact Or.inl e
    · exact Or.inr e
  by_cases h : D two
  · right
    intro w
    exact ⟨bound w,fun hw => by rcases hw with rfl|rfl; exact ok.1; exact h⟩
  · left
    intro w
    constructor
    · intro hw
      rcases bound w hw with e | rfl
      · exact e
      · contradiction
    · rintro rfl
      exact ok.1

theorem unattainable_middle (D : Word → Prop) (ok : Eligible D) :
    ¬ (∀ w, Gen D w ↔ Gen middle w) := by
  intro eqv
  rcases exact_post_alternatives D ok with lo | hi
  · have d := (eqv four).2 middle_strictly_above.2.1
    exact middle_strictly_above.2.2 (substitute (fun x hx => fromToken ((lo x).1 hx)) d)
  · have d := substitute (fun x hx => fromToken ((hi x).2 hx)) middle_strictly_below.2.1
    exact middle_strictly_below.2.2 ((eqv two).1 d)

end CSC26.IntermediateMonoid
