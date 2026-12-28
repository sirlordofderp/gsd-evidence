import OrbitChoice
import CrownHistory

/- T032. An ordered edge list records (left index, right index) at each slot.
Both orientations are admissible. The acting group uses one global swap and
one permutation shared across all slots. -/
namespace Review.Crown
open GSD21.CrownHistory
abbrev Sym (I : Type) := Equiv.Perm I × Equiv.Perm Bool
variable {I : Type}
def edge (g : Sym I) (u : I × I) : I × I :=
  if g.2 false then (g.1 u.2, g.1 u.1) else (g.1 u.1, g.1 u.2)
def move (g : Sym I) (h : List (I × I)) := h.map (edge g)
lemma other (p : Equiv.Perm Bool) : p true = !(p false) := by
  have hn : p true ≠ p false := p.injective.ne (by decide)
  cases a : p true <;> cases b : p false <;> simp_all
lemma ecomp (g f : Sym I) (u : I × I) :
    edge (g*f) u = edge g (edge f u) := by
  change (if g.2 (f.2 false) then (g.1 (f.1 u.2),g.1 (f.1 u.1))
    else (g.1 (f.1 u.1),g.1 (f.1 u.2))) = _
  cases a : f.2 false <;> cases b : g.2 false <;> simp [edge,a,b,other]
lemma comp (g f : Sym I) (h : List (I × I)) :
    move (g*f) h = move g (move f h) := by
  simp [move,List.map_map,Function.comp_def,funext (ecomp g f)]
lemma ident (h : List (I × I)) : move 1 h = h := by
  have e : edge (1 : Sym I) = id := by funext u; rfl
  simp [move,e]
def Orbit (h : List (I × I)) := {x : List (I × I) // ∃ g : Sym I, move g h = x}
def start (h : List (I × I)) : Orbit h := ⟨h,1,ident h⟩
def shift {h : List (I × I)} (g : Sym I) (x : Orbit h) : Orbit h :=
  ⟨move g x.val, by
    obtain ⟨f,hf⟩ := x.property
    exact ⟨g*f,by rw [comp,hf]⟩⟩
instance orbitAction (h : List (I × I)) : MulAction (Sym I) (Orbit h) where
  smul := shift
  one_smul x := Subtype.ext (ident x.val)
  mul_smul g f x := Subtype.ext (comp g f x.val)
local instance sideAction : MulAction (Sym I) Bool where
  smul g b := g.2 b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma fixed (g : Sym I) (h : List (I × I)) :
    g • start h = start h ↔ ∀ u ∈ h, edge g u = u := by
  have e : g • start h = start h ↔ move g h = h :=
    ⟨fun a => congrArg Subtype.val a, fun a => Subtype.ext a⟩
  rw [e]
  clear e
  induction h with
  | nil => simp [move]
  | cons u us ih => simp [move] at ih ⊢; exact fun _ => ih

lemma flip (h : List (I × I)) :
    (∃ g : Sym I, g • start h = start h ∧ g.2 false = true) ↔ Matching h := by
  rw [← flip_iff_matching]
  constructor
  · rintro ⟨g,hg,hf⟩
    refine ⟨g.1,g.1.bijective,?_⟩
    intro i j hij
    have a := (fixed g h).mp hg (i,j) hij
    simp [edge,hf] at a
    exact a.symm
  · rintro ⟨p,hp,hs⟩
    let t : Equiv.Perm Bool := ⟨Bool.not,Bool.not,by intro x; cases x <;> rfl,by intro x; cases x <;> rfl⟩
    let g : Sym I := (Equiv.ofBijective p hp,t)
    refine ⟨g,(fixed g h).mpr ?_,rfl⟩
    rintro ⟨i,j⟩ hij
    change (p j,p i) = (i,j)
    exact Prod.ext (hs i j hij).2 (hs i j hij).1

theorem choose_iff (h : List (I × I)) :
    (∃ c : Orbit h → Bool, ∀ (g : Sym I) x, c (g • x) = g.2 (c x)) ↔ ¬ Matching h := by
  have tr : ∀ x : Orbit h, ∃ g : Sym I, g • start h = x := by
    intro x
    obtain ⟨g,hg⟩ := x.property
    exact ⟨g,Subtype.ext hg⟩
  have a := GSD6.OrbitChoice.equivariant_choice_iff_fixed (start h) tr
    (fun _ (_ : Bool) => True) (fun _ _ _ _ => trivial)
  rw [← flip]
  constructor
  · rintro ⟨c,hc⟩ ⟨g,hg,ht⟩
    obtain ⟨b,_,hb⟩ := a.mp ⟨c,fun _ => trivial,hc⟩
    have he : g.2 b = b := hb g hg
    cases b <;> simp [other,ht] at he
  · intro no
    have hf : ∀ g : Sym I, g • start h = start h → g • false = false := by
      intro g hg
      change g.2 false = false
      cases ht : g.2 false
      · rfl
      · exact False.elim (no ⟨g,hg,ht⟩)
    obtain ⟨c,_,hc⟩ := a.mpr ⟨false,trivial,hf⟩
    exact ⟨c,hc⟩
#print axioms choose_iff

theorem first_conflict (h : List (I × I)) (i j : I) (old : Matching h) :
    (∃ c : Orbit ((i,j)::h) → Bool, ∀ (g : Sym I) x, c (g • x) = g.2 (c x)) ↔
    ¬ ((∀ y, Inc h i y → y = j) ∧ (∀ y, Inc h j y → y = i)) := by
  rw [choose_iff, ← flip_iff_matching, extend_iff h i j ((flip_iff_matching h).mpr old)]
#print axioms first_conflict

theorem finite_crown (n : Nat) (hn : 3 ≤ n) (h : List (Fin n × Fin n)) :
    (∃ c : Orbit h → Bool, ∀ (g : Sym (Fin n)) x, c (g • x) = g.2 (c x)) ↔
      ¬ ∃ f, Aut f ∧ (f (false,(⟨0,by omega⟩ : Fin n))).1 = true ∧ FixesSlots f h := by
  rw [choose_iff, finite_crown_threshold n hn h]
#print axioms finite_crown
end Review.Crown
