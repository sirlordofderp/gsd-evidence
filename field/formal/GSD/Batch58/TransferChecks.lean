import VisibleLabelPatch
import LossPotentials
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Review.Transfer
open GSD29.VisibleLabelPatch
open GSD27.LossPotentials
open scoped RealInnerProductSpace
noncomputable section
variable {X C T : Type} [Fintype X] [DecidableEq C] [DecidableEq T]
def rows (c : X → C) (t : X → T) (i : C) : Finset T :=
  (Finset.univ.filter fun x => c x = i).image t
lemma mem (c : X → C) (t : X → T) (i : C) (j : T) :
    j ∈ rows c t i ↔ ∃ x, c x = i ∧ t x = j := by simp [rows]

-- The disclosed value c and a finite tag must recover t.
def tagged (c : X → C) (t : X → T) (k : ℕ) :=
  ∃ a : X → Fin k, ∃ d : C → Fin k → Option T, ∀ x, d (c x) (a x) = some (t x)
theorem bridge (c : X → C) (t : X → T) (k : ℕ) :
    tagged c t k ↔ Feasible (rows c t) k := by
  constructor
  · rintro ⟨a,d,h⟩
    have existsX (i : C) (v : rows c t i) := (mem c t i v.val).mp v.property
    choose f hf using existsX
    refine ⟨fun i v => a (f i v),d,?_⟩
    intro i v
    have e := h (f i v)
    rw [(hf i v).1,(hf i v).2] at e
    exact e
  · rintro ⟨s,d,h⟩
    let v (x : X) : rows c t (c x) := ⟨t x,(mem c t _ _).mpr ⟨x,rfl,rfl⟩⟩
    exact ⟨fun x => s _ (v x), d, fun x => h _ (v x)⟩

theorem minimum [Fintype C] (c : X → C) (t : X → T) :
    tagged c t (maxDegree (rows c t)) ∧ ∀ k, tagged c t k → maxDegree (rows c t) ≤ k := by
  obtain ⟨h,b⟩ := least_alphabet (rows c t)
  exact ⟨(bridge _ _ _).mpr h,fun k a => b k ((bridge _ _ _).mp a)⟩

theorem undo [Fintype T] (c : X → C) (t : X → T) :
    tagged t c (maxDegree (rows t c)) ∧ ∀ k, tagged t c k → maxDegree (rows t c) ≤ k :=
  minimum t c

theorem path_bound {V : Type} (arc : V → V → ℝ → Prop) (θ : V → ℝ)
    (feas : ∀ i j a, arc i j a → θ j - θ i ≤ a)
    {i j : V} {w : ℝ} (p : GSD27.LossPotentials.Path arc i j w) :
    θ j - θ i ≤ w := by
  have ok : EdgeOK arc (fun x => -θ x) := by
    intro i j a h
    change -θ i - -θ j ≤ a
    linarith [feas i j a h]
  have b := (edge_iff_paths arc (fun x => -θ x)).mp ok p
  change -θ i - -θ j ≤ w at b
  linarith

variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def word (f : A → E → E) : List A → E → E
  | [] => id
  | a::w => f a ∘ word f w
lemma append (f : A → E → E) (p q : List A) (x : E) :
    word f (p++q) x = word f p (word f q x) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [word,ih]

theorem gram (f : A → E → E) (h : ∀ a x y, ⟪x,f a y⟫ = ⟪f a x,y⟫)
    (p q : List A) (x y : E) :
    ⟪x, word f (p.reverse ++ q) y⟫ = ⟪word f p x, word f q y⟫ := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    rw [List.reverse_cons,List.append_assoc,ih]
    exact h a _ _

theorem joint {S : Type} [DecidableEq S] (c : X → C) (t : X → T)
    (s : X → S) (d : S → C × T) (ok : ∀ x, d (s x) = (c x,t x)) :
    (Finset.univ.image (fun x => (c x,t x))).card ≤ (Finset.univ.image s).card := by
  have e : (fun x => (c x,t x)) = d ∘ s := funext fun x => (ok x).symm
  rw [e,← Finset.image_image]
  exact Finset.card_image_le

theorem mutual_factors [Nonempty X] (c : X → C) (t : X → T) :
    ((∃ f : C → T, ∀ x, f (c x) = t x) ∧ (∃ g : T → C, ∀ x, g (t x) = c x)) ↔
      ∀ x y, c x = c y ↔ t x = t y := by
  constructor
  · rintro ⟨⟨f,h⟩,⟨g,l⟩⟩ x y
    constructor
    · intro e
      exact (h x).symm.trans ((congrArg f e).trans (h y))
    · intro e
      exact (l x).symm.trans ((congrArg g e).trans (l y))
  · intro h
    refine ⟨⟨fun z => t (Function.invFun c z),fun x => ?_⟩,
      ⟨fun z => c (Function.invFun t z),fun x => ?_⟩⟩
    · exact (h _ _).mp (Function.invFun_eq ⟨x,rfl⟩)
    · exact (h _ _).mpr (Function.invFun_eq ⟨x,rfl⟩)

#print axioms joint
#print axioms mutual_factors
#print axioms bridge
#print axioms minimum
#print axioms undo
#print axioms path_bound
#print axioms gram
end
end Review.Transfer
