import Mathlib.Data.Matrix.Basic

/- Ω100 C62/G1: exact arithmetic with known spanning prefix residuals
   and a supplied inverse for the square sampled Hankel section. -/
namespace GSD.B25.HankelRecurrence

open scoped Matrix
open Matrix

variable {K A I : Type*} [Field K] [Fintype I] [DecidableEq I]

def samples (f : List A → K) (s : I → List A) (w : List A) : I → K :=
  fun j => f (w ++ s j)

def anchor (f : List A → K) (p s : I → List A) : Matrix I I K :=
  fun i j => f (p i ++ s j)

def shift (f : List A → K) (p s : I → List A) (a : A) : Matrix I I K :=
  fun i j => f (p i ++ ([a] ++ s j))

/-- A coefficient vector over the chosen prefix residuals reproduces
    the row on *all* allowed suffixes, not just the sampled suffixes. -/
def Represents (f : List A → K) (p : I → List A) (w : List A) (c : I → K) : Prop :=
  ∀ t : List A, f (w ++ t) = c ⬝ᵥ fun i => f (p i ++ t)

theorem coefficients_of_samples (f : List A → K) (p s : I → List A)
    (G : Matrix I I K) (hG : anchor f p s * G = 1)
    (w : List A) (c : I → K) (hc : Represents f p w c) :
    samples f s w ᵥ* G = c := by
  have hs : samples f s w = c ᵥ* anchor f p s := funext (fun j => hc (s j))
  rw [hs, vecMul_vecMul, hG, vecMul_one]

theorem append_samples (f : List A → K) (p s : I → List A)
    (G : Matrix I I K) (hG : anchor f p s * G = 1)
    (hspan : ∀ w, ∃ c, Represents f p w c) (w : List A) (a : A) :
    samples f s (w ++ [a]) = (samples f s w ᵥ* G) ᵥ* shift f p s a := by
  obtain ⟨c, hc⟩ := hspan w
  rw [coefficients_of_samples f p s G hG w c hc]
  exact funext (fun j => by
    change f ((w ++ [a]) ++ s j) = c ⬝ᵥ fun i => f (p i ++ ([a] ++ s j))
    rw [List.append_assoc]
    exact hc ([a] ++ s j))

theorem terminal_score (f : List A → K) (p s : I → List A)
    (G : Matrix I I K) (hG : anchor f p s * G = 1)
    (hspan : ∀ w, ∃ c, Represents f p w c) (w : List A) :
    f w = (samples f s w ᵥ* G) ⬝ᵥ fun i => f (p i) := by
  obtain ⟨c, hc⟩ := hspan w
  rw [coefficients_of_samples f p s G hG w c hc]
  simpa only [List.append_nil] using hc []

end GSD.B25.HankelRecurrence
