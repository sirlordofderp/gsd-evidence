import StableLabelBudget
import MathlibJointStableCover
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic

/-! CEX-013: composing distinct motion/observation interfaces can increase
the exact label budget beyond the product of the isolated budgets. -/
namespace GSD37.ComposedReadouts

open GSD29.StableLabelBudget

/-- With n = m+2, the moving prefix has n−1 positions and the last bit is fixed. -/
abbrev Bits (m : ℕ) := (Fin (m+1) → Bool) × Bool

def quiet {m : ℕ} : PEmpty → Bits m → Bits m := PEmpty.elim

def rotate {m : ℕ} (_ : Unit) (x : Bits m) : Bits m :=
  (fun i => x.1 (i+1), x.2)

def first {m : ℕ} (x : Bits m) (_ : Unit) := x.1 0
def last {m : ℕ} (x : Bits m) (_ : Unit) := x.2

def paired {m : ℕ} (x : Bits m) (q : Unit ⊕ Unit) : Bool :=
  q.elim (first x) (last x)

private theorem last_run {m : ℕ} (w : List Unit) (x : Bits m) :
    (run rotate w x).2 = x.2 := by
  induction w generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (rotate a x)

/-- Observe prefix position i by applying the single rotation exactly i.val times. -/
theorem prefix_visible {m : ℕ} (x : Bits m) (i : Fin (m+1)) :
    first (run rotate (List.replicate i.val ()) x) () = x.1 i := by
  have walk (k : ℕ) (j : Fin (m+1)) (y : Bits m) :
      (run rotate (List.replicate k ()) y).1 j = y.1 (j + (k : Fin (m+1))) := by
    induction k generalizing y with
    | zero => simp [run]
    | succ k ih =>
      rw [List.replicate_succ, run, ih]
      simp only [rotate, Nat.cast_succ]
      rw [add_assoc]
  simpa [first] using walk i.val 0 x

/-- Equality of all combined finite histories separates every pair of starts. -/
theorem combined_separates {m : ℕ} :
    Function.Injective (rowOf (rotate (m:=m)) paired) := by
  intro x y h
  have atWord (w : List Unit) (q : Unit ⊕ Unit) :
      paired (run rotate w x) q = paired (run rotate w y) q :=
    congrArg (fun r : Rows (rotate (m:=m)) paired => r.val w q) h
  apply Prod.ext
  · funext i
    simpa [paired, prefix_visible] using atWord (List.replicate i.val ()) (Sum.inl ())
  · exact atWord [] (Sum.inr ())

private theorem observe_bool_minimum {X A : Type} [Nonempty X]
    (f : A → X → X) (read : X → Unit → Bool)
    (constant : ∀ x w, read (run f w x) () = read x ())
    (occurs : Function.Surjective (fun x => read x ())) :
    LeastBudget (fun k => ∃ e : Engine X A Unit (fun _ => Bool) (Fin k),
      Valid f (fun x q b => b = read x q) e) 2 := by
  classical
  let eval (r : Rows f read) := r.val [] ()
  have hbij : Function.Bijective eval := by
    constructor
    · rintro ⟨r,x,rfl⟩ ⟨s,y,rfl⟩ h
      apply Subtype.ext
      funext w q
      cases q
      exact (constant x w).trans (h.trans (constant y w).symm)
    · intro b
      obtain ⟨x,h⟩ := occurs b
      exact ⟨rowOf f read x,h⟩
  let e := Equiv.ofBijective eval hbij
  letI : Fintype (Rows f read) := Fintype.ofEquiv Bool e.symm
  have count : Fintype.card (Rows f read) = 2 :=
    (Fintype.card_congr e).trans Fintype.card_bool
  have least := singleton_minimum_is_future_rows f read (Classical.choice ‹Nonempty X›)
  rw [count] at least
  exact (least_label_iff_least_cover _ _ (Classical.choice ‹Nonempty X›) _).mpr least

/-- With no motion, the first-bit task needs exactly two labels over all starts. -/
theorem first_minimum (m : ℕ) :
    LeastBudget (fun k => ∃ e : Engine (Bits m) PEmpty Unit (fun _ => Bool) (Fin k),
      Valid quiet (fun x q b => b = first x q) e) 2 := by
  apply observe_bool_minimum
  · intro x w
    cases w with
    | nil => rfl
    | cons a _ => exact a.elim
  · exact fun b => ⟨(fun _ => b, false),rfl⟩

/-- Prefix rotation is legal for the second task but has no effect on its last-bit readout. -/
theorem last_minimum (m : ℕ) :
    LeastBudget (fun k => ∃ e : Engine (Bits m) Unit Unit (fun _ => Bool) (Fin k),
      Valid rotate (fun x q b => b = last x q) e) 2 :=
  observe_bool_minimum _ _ (fun x w => last_run w x) (fun b => ⟨(fun _ => false,b),rfl⟩)

/-- Exact least joint budget, including actual attainment. Every n≥3 is m+2 with m≥1. -/
theorem combined_minimum (m : ℕ) :
    LeastBudget (fun k => ∃ e : Engine (Bits m) Unit (Unit ⊕ Unit) (fun _ => Bool) (Fin k),
      Valid rotate (fun x q b => b = paired x q) e) (2^(m+2)) := by
  classical
  letI := finiteRows (rotate (m:=m)) paired
  let e := Equiv.ofBijective (rowOf (rotate (m:=m)) paired)
    ⟨combined_separates, by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩⟩
  have card : Fintype.card (Rows (rotate (m:=m)) paired) = 2^(m+2) := by
    rw [← Fintype.card_congr e]
    simp [Bits, Fintype.card_fun, pow_succ]
  let x : Bits m := (fun _ => false, false)
  have least := singleton_minimum_is_future_rows (rotate (m:=m)) paired x
  rw [card] at least
  exact (least_label_iff_least_cover _ _ x _).mpr least

/-- The product comparison fails strictly for every stated size n ≥ 3. -/
theorem strict_gap {n : ℕ} (hn : 3 ≤ n) : 2 * 2 < 2^n := by
  calc
    2 * 2 < 2^3 := by decide
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) hn

theorem every_stated_size {n : ℕ} (hn : 3 ≤ n) :
    let m := n-2
    LeastBudget (fun k => ∃ e : Engine (Bits m) PEmpty Unit (fun _ => Bool) (Fin k),
      Valid quiet (fun x q b => b = first x q) e) 2 ∧
    LeastBudget (fun k => ∃ e : Engine (Bits m) Unit Unit (fun _ => Bool) (Fin k),
      Valid rotate (fun x q b => b = last x q) e) 2 ∧
    LeastBudget (fun k => ∃ e : Engine (Bits m) Unit (Unit ⊕ Unit) (fun _ => Bool) (Fin k),
      Valid rotate (fun x q b => b = paired x q) e) (2^n) ∧ 2*2 < 2^n := by
  dsimp
  have h : n-2+2 = n := Nat.sub_add_cancel (by omega)
  exact ⟨first_minimum _, last_minimum _, by simpa only [h] using combined_minimum (n-2), strict_gap hn⟩

open UCFH.Operational UCFH.OperationalMinimum UCFH.ExactSharedComposition in
/-- Under one shared motion grammar, equality of joint starts is the
intersection, and the quotient injects into the product with the stated bound. -/
theorem shared_grammar {S A Q₁ Q₂ O : Type}
    (step : A → S → S) (f : Q₁ → S → O) (g : Q₂ → S → O)
    [Fintype (QState (unionBank step f g))] [Fintype (QState (bank step f))]
    [Fintype (QState (bank step g))] :
    (∀ x y, BehEq (unionBank step f g) x y ↔ BehEq (bank step f) x y ∧ BehEq (bank step g) x y) ∧
    Function.Injective (pairProjection step f g) ∧
    Fintype.card (QState (unionBank step f g)) ≤
      Fintype.card (QState (bank step f)) * Fintype.card (QState (bank step g)) :=
  ⟨bank_union_iff step f g, pairProjection_injective step f g, joint_card_le_product step f g⟩

end GSD37.ComposedReadouts
