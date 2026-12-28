import Mathlib.Tactic
namespace GSD7.Genesis109
variable {I : Type} (A : I → Bool → Prop)
def reaches (x : I → Bool) := ∀ i, A i (x i)
noncomputable def low (i : I) : Bool := by classical exact decide (¬ A i false)
noncomputable def high (i : I) : Bool := by classical exact decide (A i true)
theorem cube_exact (total : ∀ i, A i false ∨ A i true) (x : I → Bool) :
    reaches A x ↔ (∀ i, low A i ≤ x i) ∧ (∀ i, x i ≤ high A i) := by
  classical
  constructor
  · intro h; constructor
    · intro i; specialize h i; cases hx : x i <;> simp_all [low]
    · intro i; specialize h i; cases hx : x i <;> simp_all [high]
  · rintro ⟨h,k⟩ i
    specialize h i; specialize k i; specialize total i
    by_cases f : A i false <;> by_cases t : A i true <;> cases hx : x i <;> simp_all [low,high] <;> contradiction
theorem extremes (total : ∀ i, A i false ∨ A i true) :
    reaches A (low A) ∧ reaches A (high A) := by
  classical
  constructor <;> intro i <;> specialize total i
  · by_cases e : A i false <;> simp_all [low]
  · by_cases e : A i true <;> simp_all [high]

theorem monotonetrue (F : (I → Bool) → Bool → Prop)
   (family : Set ((I → Bool) → Bool))
   (hf : ∀ x b, F x b ↔ ∃ f ∈ family, f x = b)
   (mono : ∀ f ∈ family, Monotone f) (total : ∀ i, A i false ∨ A i true) :
   (∃ x, reaches A x ∧ F x true) ↔ F (high A) true := by
  constructor
  · rintro ⟨x,hx,t⟩
    obtain ⟨f,hf',he⟩ := (hf _ _).1 t
    have g := mono f hf' ((cube_exact A total x).1 hx).2
    rw [he] at g
    exact (hf _ _).2 ⟨f,hf',by cases h : f (high A) <;> simp_all; contradiction⟩
  · intro h; exact ⟨_,(extremes A total).2,h⟩
theorem monotonefalse (family : Set ((I → Bool) → Bool)) (mono : ∀ f ∈ family, Monotone f)
   (total : ∀ i, A i false ∨ A i true) :
   (∃ x, reaches A x ∧ ∃ f ∈ family, f x = false) ↔ ∃ f ∈ family, f (low A) = false := by
  constructor
  · rintro ⟨x,hx,f,hf,he⟩
    have g := mono f hf ((cube_exact A total x).1 hx).1
    rw [he] at g
    exact ⟨f,hf,by cases h : f (low A) <;> simp_all; contradiction⟩
  · intro h; exact ⟨_,(extremes A total).1,h⟩
end GSD7.Genesis109

#print axioms GSD7.Genesis109.cube_exact
#print axioms GSD7.Genesis109.extremes
#print axioms GSD7.Genesis109.monotonetrue
#print axioms GSD7.Genesis109.monotonefalse
