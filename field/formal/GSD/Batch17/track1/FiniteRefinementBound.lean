import Mathlib.Data.Fintype.Card
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic

namespace GSD17.SharpDepth
variable {X A O : Type*}
def run (step : X → A → X) (x : X) : List A → X
  | [] => x
  | a :: w => run step (step x a) w

def same (step : X → A → X) (out : X → O) (n : ℕ) : Setoid X where
  r x y := ∀ w : List A, w.length ≤ n → out (run step x w) = out (run step y w)
  iseqv := ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm,
    fun h g w hw => (h w hw).trans (g w hw)⟩

variable (step : X → A → X) (out : X → O)
private def forget (n : ℕ) :
    Quotient (same step out (n+1)) → Quotient (same step out n) :=
  @Quotient.map X X (same step out (n+1)) (same step out n) id (fun _ _ h w hw => h w (Nat.le_succ_of_le hw))

def Stable (n : ℕ) : Prop :=
  ∀ x y, (same step out n).Rel x y → (same step out (n+1)).Rel x y

theorem stable_all_words (n : ℕ) (h : Stable step out n) (x y : X)
    (hxy : (same step out n).Rel x y) (w : List A) :
    out (run step x w) = out (run step y w) := by
  induction w generalizing x y with
  | nil => exact hxy [] (Nat.zero_le _)
  | cons a _v ih =>
    apply ih
    intro w hw
    exact h x y hxy (a :: w) (Nat.succ_le_succ hw)

variable [Fintype X]
noncomputable def classes (n : ℕ) : ℕ := Nat.card (Quotient (same step out n))

theorem strict_increases_classes (n : ℕ) (hs : ¬ Stable step out n) :
    classes step out n < classes step out (n+1) := by
  classical
  letI := Fintype.ofFinite (Quotient (same step out n))
  letI := Fintype.ofFinite (Quotient (same step out (n+1)))
  unfold classes
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective (forget step out n)
  · intro q
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨Quotient.mk _ x, rfl⟩
  · intro hinj
    apply hs
    intro x y hxy
    apply Quotient.exact
    apply hinj
    exact Quotient.sound hxy

theorem classes_bounded (n : ℕ) : classes step out n ≤ Fintype.card X := by
  classical
  letI := Fintype.ofFinite (Quotient (same step out n))
  rw [classes, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ (@surjective_quotient_mk' X (same step out n))

theorem stabilization_bound : ∃ n ≤ Fintype.card X - classes step out 0, Stable step out n := by
  by_contra! hn
  let d := Fintype.card X - classes step out 0
  have inc (k) (hk : k ≤ d+1) : classes step out 0 + k ≤ classes step out k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : k ≤ d := by omega
      have ih' := ih (by omega)
      have lt := strict_increases_classes step out k (hn k hle)
      omega
  have h := inc (d+1) le_rfl
  have h' := classes_bounded step out (d+1)
  dsimp [d] at h h'
  omega

theorem bounded_words_suffice [Nonempty X] (x y : X) :
    (same step out (Fintype.card X - 1)).Rel x y ↔
    ∀ w, out (run step x w) = out (run step y w) := by
  obtain ⟨n, hn, hs⟩ := stabilization_bound step out
  have hpos : 0 < classes step out 0 := by
    classical
    unfold classes
    letI : Nonempty (Quotient (same step out 0)) := ⟨Quotient.mk _ x⟩
    exact Nat.card_pos
  constructor
  · intro h
    apply stable_all_words step out n hs x y
    intro w hw
    exact h w (by omega)
  · intro h w _; exact h w
end GSD17.SharpDepth
