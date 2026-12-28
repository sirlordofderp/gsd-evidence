import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic

namespace GSD8.Ancestry
variable {I V : Type} [DecidableEq I]

/-- One fixed binary preparation circuit output; leaves read input coordinates. -/
inductive Cell (I V : Type) : Nat → Type where
  | raw (i : I) : Cell I V 0
  | combine {t : Nat} (op : V → V → V) (l r : Cell I V t) : Cell I V (t+1)

def val {t} (c : Cell I V t) (x : I → V) : V :=
  match c with
  | .raw i => x i
  | .combine op l r => op (val l x) (val r x)

def deps {t} (c : Cell I V t) : Finset I :=
  match c with
  | .raw i => {i}
  | .combine _ l r => deps l ∪ deps r

theorem cell_bound {t} (c : Cell I V t) : (deps c).card ≤ 2^t := by
  induction c with
  | raw => simp [deps]
  | @combine t _ l r hl hr =>
    simp only [deps,pow_succ]
    have h := Finset.card_union_le (deps l) (deps r)
    omega

theorem eval_local {t} (c : Cell I V t) (x y : I → V)
    (h : ∀ i ∈ deps c, x i = y i) : val c x = val c y := by
  induction c with
  | raw i => exact h i (by simp [deps])
  | combine op l r hl hr =>
    simp only [val]
    rw [hl (fun i hi => h i (Finset.mem_union_left _ hi)),
        hr (fun i hi => h i (Finset.mem_union_right _ hi))]

inductive Decoder (I V A : Type) (t : Nat) : Nat → Type where
  | done (a : A) : Decoder I V A t 0
  | read {q} (c : Cell I V t) (next : V → Decoder I V A t q) : Decoder I V A t (q+1)

variable {A : Type} {t q : Nat}

def output {q : Nat} (d : Decoder I V A t q) (x : I → V) : A :=
  match d with
  | .done a => a
  | .read c next => output (next (val c x)) x

def seen {q : Nat} (d : Decoder I V A t q) (x : I → V) : Finset I :=
  match d with
  | .done _ => ∅
  | .read c next => deps c ∪ seen (next (val c x)) x

theorem leaf_bound (d : Decoder I V A t q) (x : I → V) : (seen d x).card ≤ q*2^t := by
  induction d with
  | done _ => simp [seen]
  | @read q c next ih =>
    simp only [seen,Nat.succ_mul]
    have h := Finset.card_union_le (deps c) (seen (next (val c x)) x)
    have a := cell_bound c
    have b := ih (val c x)
    omega

theorem leaf_local (d : Decoder I V A t q) (x y : I → V)
    (h : ∀ i ∈ seen d x, x i = y i) : output d x = output d y := by
  induction d with
  | done a => rfl
  | read c next ih =>
    have he := eval_local c x y (fun i hi => h i (Finset.mem_union_left _ hi))
    have hr := ih (val c x) (fun i hi => h i (Finset.mem_union_right _ hi))
    simpa only [output,← he] using hr

/-- On every input there is a target-changing, decoder-indistinguishable neighbor
if every coordinate of a sufficiently long designated span is locally essential. -/
theorem blind_neighbor (d : Decoder I V A t q) (target : (I → V) → A)
    (span : Finset I) (x : I → V) (long : q*2^t < span.card)
    (essential : ∀ i ∈ span, ∃ y : I → V, (∀ j, j ≠ i → x j = y j) ∧ target y ≠ target x) :
    ∃ y : I → V, output d x = output d y ∧ target y ≠ target x := by
  classical
  have notAll : ¬ span ⊆ seen d x := by
    intro h
    exact (not_lt_of_ge ((Finset.card_le_card h).trans (leaf_bound d x))) long
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp notAll
  obtain ⟨y,agree,change⟩ := essential i hi
  exact ⟨y,leaf_local d x y (fun j hj => agree j (fun eq => hn (eq ▸ hj))),change⟩

/-- Varying an untouched group factor permits each desired product exactly once. -/
theorem unique_missing {G : Type} [Group G] (left right goal : G) :
    ∃! x : G, left * x * right = goal := by
  refine ⟨left⁻¹ * goal * right⁻¹, ?_, ?_⟩
  · simp [mul_assoc]
  · intro y hy
    rw [← hy]
    simp [mul_assoc]

end GSD8.Ancestry
