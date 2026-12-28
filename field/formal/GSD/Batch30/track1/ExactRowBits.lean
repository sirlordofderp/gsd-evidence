import StableLabelBudget
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators

/-! BRG-007: reuse the exact online engine and the class-label theorem of B29.
    Width means actual Boolean words; unoccupied code words carry no additional memory. -/
namespace GSD30.ExactRowBits

open GSD29.StableLabelBudget

variable {X A Q : Type} {R : Q → Type}

def Feasible (f : A → X → X) (obs : X → (q : Q) → R q) (L : Type) :=
  ∃ m : Engine X A Q R L, Valid f (fun x q r => r = obs x q) m

/-- Extend an exact engine to any larger alphabet, with an arbitrary decoding on unused labels. -/
theorem pad {L M : Type} [Nonempty L] (f : A → X → X) (obs : X → (q : Q) → R q)
    (m : Engine X A Q R L) (h : Valid f (fun x q r => r = obs x q) m) (e : L ↪ M) :
    Feasible f obs M := by
  classical
  let d := Function.invFun e
  have left : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
  let n : Engine X A Q R M := ⟨fun x => e (m.init x),
    fun a i => e (m.step a (d i)), fun i => m.out (d i)⟩
  have along (w : List A) (i : L) : run n.step w (e i) = e (run m.step w i) := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih =>
      change run n.step w (e (m.step a (d (e i)))) = e (run m.step w (m.step a i))
      rw [left, ih]
  refine ⟨n, ?_⟩
  intro x w q
  change m.out (d (run n.step w (e (m.init x)))) q = obs (run f w x) q
  rw [along, left]
  exact h x w q

theorem bits_feasible_iff (f : A → X → X) (obs : X → (q : Q) → R q) (x₀ : X)
    [Fintype (Rows f obs)] (b : Nat) :
    Feasible f obs (Fin b → Bool) ↔ Fintype.card (Rows f obs) ≤ 2 ^ b := by
  classical
  haveI : Nonempty (Rows f obs) := ⟨rowOf f obs x₀⟩
  have cardB : Fintype.card (Fin b → Bool) = 2 ^ b := by simp [Fintype.card_fun]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨e⟩ := exact_rows_inject f obs m hm
    rw [← cardB]
    exact Fintype.card_le_of_injective _ e.injective
  · intro h
    rw [← cardB] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact pad f obs _ (exact_rows_attain f obs) e

theorem minimum_bits (f : A → X → X) (obs : X → (q : Q) → R q) (x₀ : X)
    [Fintype (Rows f obs)] :
    LeastBudget (fun b => Feasible f obs (Fin b → Bool)) (Nat.clog 2 (Fintype.card (Rows f obs))) := by
  have hb (b : Nat) := (bits_feasible_iff f obs x₀ b).trans (Nat.le_pow_iff_clog_le (by decide : 1 < 2))
  exact ⟨(hb _).mpr (Nat.le_refl _), fun b h => (hb b).mp h⟩

theorem singleton_zero_bits (f : A → X → X) (obs : X → (q : Q) → R q) (x₀ : X)
    [Fintype (Rows f obs)] (one : Fintype.card (Rows f obs) = 1) :
    LeastBudget (fun b => Feasible f obs (Fin b → Bool)) 0 := by
  simpa only [one, Nat.clog_one_right] using minimum_bits f obs x₀

theorem rounding_loses_count : (3 : Nat) ≠ 4 ∧ Nat.clog 2 3 = Nat.clog 2 4 := by decide

def markedBool (x : Bool) (_ : Unit) : Bool := x
def stay (_ : Unit) (x : Bool) := x
def flip (_ : Unit) (x : Bool) := !x

theorem visible_bool_rows (f : Unit → Bool → Bool) :
    letI := finiteRows f markedBool
    Fintype.card (Rows f markedBool) = 2 := by
  classical
  letI := finiteRows f markedBool
  have eqv : Bool ≃ Rows f markedBool := Equiv.ofBijective (rowOf f markedBool) (by
    constructor
    · intro x y h
      exact congrArg (fun r : Rows f markedBool => r.val [] ()) h
    · rintro ⟨r, x, rfl⟩
      exact ⟨x, rfl⟩)
  exact (Fintype.card_congr eqv).symm.trans Fintype.card_bool

/-- Both full-readout actions have exactly two future rows. Their transitions are not even conjugate. -/
theorem count_loses_action :
    (letI := finiteRows stay markedBool; Fintype.card (Rows stay markedBool) = 2) ∧
    (letI := finiteRows flip markedBool; Fintype.card (Rows flip markedBool) = 2) ∧
    ¬ ∃ e : Bool ≃ Bool, ∀ x, e (stay () x) = flip () (e x) := by
  refine ⟨visible_bool_rows _, visible_bool_rows _, ?_⟩
  rintro ⟨e, he⟩
  have h := he (e.symm false)
  simp only [stay, flip, Equiv.apply_symm_apply] at h
  contradiction

end GSD30.ExactRowBits
