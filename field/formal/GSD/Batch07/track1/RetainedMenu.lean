import Lean

namespace GSD7.Menu
variable {X A T : Type}
def run (act : A → X → X) (x : X) : List A → X
| [] => x
| a::w => run act (act a x) w

def invisible (act : A → X → X) (test : T → X → Bool)
    (actions : A → Prop) (tests : T → Prop) (x y : X) : Prop :=
  ∀ w : List A, (∀ a ∈ w, actions a) → ∀ t, tests t → test t (run act x w) = test t (run act y w)

def compatible (act : A → X → X) (test : T → X → Bool)
    (actions : A → Prop) (tests : T → Prop) (R : X → X → Prop) : Prop :=
  (∀ x y, R x y → ∀ a, actions a → R (act a x) (act a y)) ∧
  (∀ x y, R x y → ∀ t, tests t → test t x = test t y)

theorem characterization (act : A → X → X) (test : T → X → Bool)
    (as : A → Prop) (ts : T → Prop) :
    let K := invisible act test as ts
    Equivalence K ∧ compatible act test as ts K ∧
    ∀ R, compatible act test as ts R → ∀ x y, R x y → K x y := by
  dsimp only
  refine ⟨⟨fun x w _ t _ => rfl, fun h w hw t ht => (h w hw t ht).symm,
    fun h g w hw t ht => (h w hw t ht).trans (g w hw t ht)⟩,⟨?_,?_⟩,?_⟩
  · intro x y h a ha w hw t ht
    exact h (a::w) (by intro b hb; cases List.mem_cons.mp hb with
                       | inl e => exact e ▸ ha
                       | inr h' => exact hw _ h') t ht
  · intro x y h t ht
    exact h [] (by simp) t ht
  · intro R hc x y h w
    induction w generalizing x y with
    | nil => exact fun _ => hc.2 _ _ h
    | cons a w ih =>
      intro hw t ht
      exact ih _ _ (hc.1 _ _ h _ (hw _ (by simp))) (fun b hb => hw b (List.mem_cons_of_mem _ hb)) _ ht

theorem hit_all_coarsenings (act : A → X → X) (test : T → X → Bool)
    (as : A → Prop) (ts : T → Prop) :
    let all := invisible act test (fun _ => True) (fun _ => True)
    let keep := invisible act test as ts
    (∀ x y, keep x y → all x y) ↔
    ∀ R : X → X → Prop, Equivalence R → (∀ x y, all x y → R x y) →
      (∃ x y, R x y ∧ ¬all x y) → ¬compatible act test as ts R := by
  dsimp only
  constructor
  · rintro h R _ _ ⟨x,y,hr,hn⟩ hc
    exact hn (h _ _ ((characterization act test as ts).2.2 _ hc _ _ hr))
  · intro h x y hkeep
    apply Classical.byContradiction
    intro hbad
    have z := characterization act test as ts
    exact h _ z.1 (fun _ _ ha w _ t _ => ha w (fun _ _ => trivial) t trivial)
      ⟨x,y,hkeep,hbad⟩ z.2.1

end GSD7.Menu
