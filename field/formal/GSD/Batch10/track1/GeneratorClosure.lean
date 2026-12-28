import Mathlib.Tactic

namespace GSD10.GeneratorClosure

variable {V A : Type*} [AddCommGroup V] [Module ℝ V]
def act (L : A → V →ₗ[ℝ] V) : List A → V → V
  | [],v => v
  | a::w,v => L a (act L w v)

theorem words_stay (L : A → V →ₗ[ℝ] V) (W : Submodule ℝ V)
    (stable : ∀ a, ∀ v ∈ W, L a v ∈ W) (x : V) (hx : x ∈ W) (w : List A) :
    act L w x ∈ W := by
  induction w with
  | nil => exact hx
  | cons a w ih => exact stable a _ ih

theorem no_later_contrast (L : A → V →ₗ[ℝ] V) (W : Submodule ℝ V)
    (stable : ∀ a, ∀ v ∈ W, L a v ∈ W) (z : V →ₗ[ℝ] ℝ)
    (invisible : ∀ v ∈ W, z v = 0) (x : V) (hx : x ∈ W) (w : List A) :
    z (act L w x) = 0 := invisible _ (words_stay L W stable x hx w)

end GSD10.GeneratorClosure
