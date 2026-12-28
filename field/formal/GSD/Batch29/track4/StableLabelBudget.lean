import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-! BRG-013. Total updates, all starts and finite words, passive terminal queries.
A label is the entire online memory. Cover cells below are nonempty. -/
namespace GSD29.StableLabelBudget

variable {X A Q L : Type} {R : Q → Type}

def run {S : Type} (step : A → S → S) : List A → S → S
  | [], x => x
  | a :: w, x => run step w (step a x)

theorem run_append {S : Type} (step : A → S → S) (u v : List A) (x : S) :
    run step (u ++ v) x = run step v (run step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (step a x)

theorem run_snoc {S : Type} (step : A → S → S) (w : List A) (a : A) (x : S) :
    run step (w ++ [a]) x = step a (run step w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b _ ih => exact ih (step b x)

structure Engine (X A Q : Type) (R : Q → Type) (L : Type) where
  init : X → L
  step : A → L → L
  out : L → (q : Q) → R q

def Valid (f : A → X → X) (B : X → (q : Q) → R q → Prop) (m : Engine X A Q R L) : Prop :=
  ∀ x w q, B (run f w x) q (m.out (run m.step w (m.init x)) q)

structure Cover (f : A → X → X) (B : X → (q : Q) → R q → Prop) (L : Type) where
  cell : L → X → Prop
  occupied : ∀ i, ∃ x, cell i x
  starts : ∀ x, ∃ i, cell i x
  compatible : ∀ i q, ∃ r, ∀ x, cell i x → B x q r
  stable : ∀ a i, ∃ j, ∀ x, cell i x → cell j (f a x)

theorem cover_from_engine (f : A → X → X) (B : X → (q : Q) → R q → Prop)
    (x₀ : X) (m : Engine X A Q R L) (h : Valid f B m) : Nonempty (Cover f B L) := by
  classical
  let C (i : L) (x : X) := ∃ y w, run f w y = x ∧ run m.step w (m.init y) = i
  have start (x : X) : C (m.init x) x := ⟨x, [], rfl, rfl⟩
  have next (a : A) {i x} (hc : C i x) : C (m.step a i) (f a x) := by
    obtain ⟨y, w, rfl, rfl⟩ := hc
    exact ⟨y, w ++ [a], run_snoc f w a y, run_snoc m.step w a (m.init y)⟩
  -- Unused hardware labels are padded by a reachable support, never an empty cell.
  let g (i : L) := if ∃ x, C i x then i else m.init x₀
  have fix {i : L} (hi : ∃ x, C i x) : g i = i := by simp [g, hi]
  have occ (i : L) : ∃ x, C (g i) x := by
    by_cases hi : ∃ x, C i x
    · simpa only [fix hi] using hi
    · simpa [g, hi] using (show ∃ x, C (m.init x₀) x from ⟨x₀, start x₀⟩)
  refine ⟨{ cell := fun i => C (g i), occupied := occ, starts := ?_,
            compatible := ?_, stable := ?_ }⟩
  · intro x
    exact ⟨m.init x, by simpa only [fix ⟨x, start x⟩] using start x⟩
  · intro i q
    refine ⟨m.out (g i) q, ?_⟩
    intro x hx
    obtain ⟨y, w, hy, hw⟩ := hx
    rw [← hy, ← hw]
    exact h y w q
  · intro a i
    obtain ⟨y, hy⟩ := occ i
    refine ⟨m.step a (g i), ?_⟩
    intro x hx
    rw [fix ⟨f a y, next a hy⟩]
    exact next a hx

theorem engine_from_cover (f : A → X → X) (B : X → (q : Q) → R q → Prop)
    (c : Cover f B L) : ∃ m : Engine X A Q R L, Valid f B m := by
  classical
  let m : Engine X A Q R L :=
    ⟨fun x => (c.starts x).choose, fun a i => (c.stable a i).choose,
      fun i q => (c.compatible i q).choose⟩
  have maintain (w : List A) (x : X) (i : L) (hi : c.cell i x) :
      c.cell (run m.step w i) (run f w x) := by
    induction w generalizing x i with
    | nil => exact hi
    | cons a _ ih => exact ih _ _ ((c.stable a i).choose_spec x hi)
  exact ⟨m, fun x w q => (c.compatible _ q).choose_spec _ (maintain w x _ (c.starts x).choose_spec)⟩

theorem feasible_iff_stable (f : A → X → X) (B : X → (q : Q) → R q → Prop)
    (x₀ : X) : (∃ m : Engine X A Q R L, Valid f B m) ↔ Nonempty (Cover f B L) :=
  ⟨fun ⟨m, h⟩ => cover_from_engine f B x₀ m h, fun ⟨c⟩ => engine_from_cover f B c⟩

theorem prepared_starts_iff_on_reachable_carrier {P : Type} (start : P → X)
    (f : A → X → X) (B : X → (q : Q) → R q → Prop)
    (reach : ∀ x, ∃ p u, run f u (start p) = x) :
    (∃ m : Engine P A Q R L, ∀ p w q, B (run f w (start p)) q (m.out (run m.step w (m.init p)) q)) ↔
      ∃ n : Engine X A Q R L, Valid f B n := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    let p (x : X) := (reach x).choose
    let u (x : X) := (reach x).choose_spec.choose
    have hits (x : X) : run f (u x) (start (p x)) = x := (reach x).choose_spec.choose_spec
    let n : Engine X A Q R L := ⟨fun x => run m.step (u x) (m.init (p x)), m.step, m.out⟩
    refine ⟨n, ?_⟩
    intro x w q
    have h := hm (p x) (u x ++ w) q
    simpa only [run_append, hits] using h
  · rintro ⟨n, hn⟩
    exact ⟨⟨fun p => n.init (start p), n.step, n.out⟩, fun p w q => hn (start p) w q⟩

def LeastBudget (P : Nat → Prop) (k : Nat) := P k ∧ ∀ n, P n → k ≤ n

theorem least_label_iff_least_cover (f : A → X → X) (B : X → (q : Q) → R q → Prop)
    (x₀ : X) (k : Nat) :
    LeastBudget (fun n => ∃ m : Engine X A Q R (Fin n), Valid f B m) k ↔
      LeastBudget (fun n => Nonempty (Cover f B (Fin n))) k := by
  constructor
  · intro ⟨hk, hl⟩
    exact ⟨(feasible_iff_stable f B x₀).mp hk, fun n h => hl n ((feasible_iff_stable f B x₀).mpr h)⟩
  · intro ⟨hk, hl⟩
    exact ⟨(feasible_iff_stable f B x₀).mpr hk, fun n h => hl n ((feasible_iff_stable f B x₀).mp h)⟩

theorem commuting_labels_are_fibres (f : A → X → X) (m : Engine X A Q R L)
    (comm : ∀ a x, m.init (f a x) = m.step a (m.init x)) (x : X) (w : List A) :
    m.init (run f w x) = run m.step w (m.init x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a _ ih => exact (ih (f a x)).trans (congrArg (run m.step _) (comm a x))

theorem commuting_reachable_support_iff (f : A → X → X) (m : Engine X A Q R L)
    (comm : ∀ a x, m.init (f a x) = m.step a (m.init x)) (i : L) (x : X) :
    (∃ y w, run f w y = x ∧ run m.step w (m.init y) = i) ↔ m.init x = i := by
  constructor
  · rintro ⟨y, w, rfl, rfl⟩
    exact commuting_labels_are_fibres f m comm y w
  · intro h
    exact ⟨x, [], rfl, h⟩

theorem disjoint_cover_gives_commuting_engine (f : A → X → X) (B : X → (q : Q) → R q → Prop)
    (c : Cover f B L) (unique : ∀ i j x, c.cell i x → c.cell j x → i = j) :
    ∃ m : Engine X A Q R L, Valid f B m ∧ ∀ a x, m.init (f a x) = m.step a (m.init x) := by
  classical
  let m : Engine X A Q R L :=
    ⟨fun x => (c.starts x).choose, fun a i => (c.stable a i).choose,
      fun i q => (c.compatible i q).choose⟩
  have comm (a : A) (x : X) : m.init (f a x) = m.step a (m.init x) :=
    unique _ _ _ (c.starts _).choose_spec ((c.stable a _).choose_spec x (c.starts x).choose_spec)
  refine ⟨m, ?_, comm⟩
  intro x w q
  rw [← commuting_labels_are_fibres f m comm x w]
  exact (c.compatible _ q).choose_spec _ (c.starts _).choose_spec

-- The central state accepts either answer. Both peripheral states are sent
-- to the peripheral state selected by the action, but the center never moves.
def push (a : Bool) : Option Bool → Option Bool
  | none => none
  | some _ => some a

def tolerant (x : Option Bool) (_ : Unit) (r : Bool) := x = none ∨ x = some r

def twoCell : Cover push tolerant Bool where
  cell i x := x = none ∨ x = some i
  occupied i := ⟨some i, Or.inr rfl⟩
  starts x := by cases x with
               | none => exact ⟨false, Or.inl rfl⟩
               | some i => exact ⟨i, Or.inr rfl⟩
  compatible i _ := ⟨i, fun _ h => h⟩
  stable a _ := ⟨a, fun x _ => by cases x <;> simp [push]⟩

theorem overlap_suffices : (twoCell.cell false none ∧ twoCell.cell true none) ∧
    ∃ m : Engine (Option Bool) Bool Unit (fun _ => Bool) Bool, Valid push tolerant m :=
  ⟨⟨Or.inl rfl, Or.inl rfl⟩, engine_from_cover _ _ twoCell⟩

theorem commuting_example_injective (m : Engine (Option Bool) Bool Unit (fun _ => Bool) L)
    (valid : Valid push tolerant m) (comm : ∀ a x, m.init (push a x) = m.step a (m.init x)) :
    Function.Injective m.init := by
  have side (b : Bool) : m.out (m.init (some b)) () = b := by
    have h := valid (some b) [] ()
    simpa [tolerant, run, eq_comm] using h
  have dis : m.init (some false) ≠ m.init (some true) := by
    intro h
    have e := congrArg (fun i => m.out i ()) h
    simp only [side] at e
  have mid (b : Bool) : m.init none ≠ m.init (some b) := by
    intro e
    have collide (a : Bool) : m.init none = m.init (some a) :=
      (comm a none).trans ((congrArg (m.step a) e).trans (comm a (some b)).symm)
    exact dis ((collide false).symm.trans (collide true))
  intro x y e
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact False.elim (mid b e)
  | some a =>
    cases y with
    | none => exact False.elim (mid a e.symm)
    | some b => exact congrArg some ((side a).symm.trans ((congrArg (fun i => m.out i ()) e).trans (side b)))

theorem any_partition_needs_three [Fintype L] (c : Cover push tolerant L)
    (unique : ∀ i j x, c.cell i x → c.cell j x → i = j) : 3 ≤ Fintype.card L := by
  obtain ⟨m, hm, comm⟩ := disjoint_cover_gives_commuting_engine _ _ c unique
  simpa only [Fintype.card_option, Fintype.card_bool] using
    Fintype.card_le_of_injective _ (commuting_example_injective m hm comm)

/-- Type of actually occurring full future signatures, not all possible functions. -/
def Rows (f : A → X → X) (obs : X → (q : Q) → R q) :=
  { row : List A → (q : Q) → R q // ∃ x : X, row = fun w q => obs (run f w x) q }

def rowOf (f : A → X → X) (obs : X → (q : Q) → R q) (x : X) : Rows f obs :=
  ⟨fun w q => obs (run f w x) q, x, rfl⟩

noncomputable def finiteRows (f : A → X → X) (obs : X → (q : Q) → R q) [Fintype X] : Fintype (Rows f obs) := by
  classical
  apply Fintype.ofSurjective (rowOf f obs)
  rintro ⟨r, x, rfl⟩
  exact ⟨x, rfl⟩

def rowEngine (f : A → X → X) (obs : X → (q : Q) → R q) : Engine X A Q R (Rows f obs) where
  init := rowOf f obs
  step a r := ⟨fun w q => r.val (a :: w) q, by
    obtain ⟨x, hx⟩ := r.property
    exact ⟨f a x, by simp only [hx, run]⟩⟩
  out r := r.val []

theorem exact_rows_attain (f : A → X → X) (obs : X → (q : Q) → R q) :
    Valid f (fun x q r => r = obs x q) (rowEngine f obs) := by
  have comm (a : A) (x : X) : (rowEngine f obs).init (f a x) =
      (rowEngine f obs).step a ((rowEngine f obs).init x) := rfl
  intro x w q
  rw [← commuting_labels_are_fibres f _ comm x w]
  rfl

theorem exact_rows_inject (f : A → X → X) (obs : X → (q : Q) → R q) (m : Engine X A Q R L)
    (h : Valid f (fun x q r => r = obs x q) m) : Nonempty (Rows f obs ↪ L) := by
  classical
  refine ⟨⟨fun r => m.init r.property.choose, ?_⟩⟩
  intro r s e
  apply Subtype.ext
  rw [r.property.choose_spec, s.property.choose_spec]
  funext w q
  exact (h _ w q).symm.trans ((congrArg (fun i => m.out (run m.step w i) q) e).trans (h _ w q))

def relabel (m : Engine X A Q R L) {M : Type} (e : L ≃ M) : Engine X A Q R M where
  init x := e (m.init x)
  step a i := e (m.step a (e.symm i))
  out i := m.out (e.symm i)

theorem relabel_valid (f : A → X → X) (B : X → (q : Q) → R q → Prop) (m : Engine X A Q R L)
    (h : Valid f B m) {M : Type} (e : L ≃ M) : Valid f B (relabel m e) := by
  have maprun (w : List A) (i : L) : run (relabel m e).step w (e i) = e (run m.step w i) := by
    induction w generalizing i with
    | nil => rfl
    | cons a _ ih => simpa only [run, relabel, Equiv.symm_apply_apply] using ih (m.step a i)
  intro x w q
  change B _ q (m.out (e.symm (run (relabel m e).step w (e (m.init x)))) q)
  simpa only [maprun, Equiv.symm_apply_apply] using h x w q

theorem finite_least_exists (f : A → X → X) (B : X → (q : Q) → R q → Prop) [Fintype X] (x₀ : X)
    (possible : ∀ x q, ∃ r, B x q r) :
    ∃ k, LeastBudget (fun n => ∃ m : Engine X A Q R (Fin n), Valid f B m) k ∧
      LeastBudget (fun n => Nonempty (Cover f B (Fin n))) k := by
  classical
  let full : Engine X A Q R X := ⟨id, f, fun x q => (possible x q).choose⟩
  have hf : Valid f B full := fun x w q => (possible (run f w x) q).choose_spec
  let P := fun n => ∃ m : Engine X A Q R (Fin n), Valid f B m
  have ex : ∃ n, P n := ⟨_, _, relabel_valid _ _ full hf (Fintype.equivFin X)⟩
  have least : LeastBudget P (Nat.find ex) := ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  exact ⟨Nat.find ex, least, (least_label_iff_least_cover f B x₀ _).mp least⟩

theorem empty_start_zero_minima (f : A → X → X) (B : X → (q : Q) → R q → Prop) (empty : X → False) :
    LeastBudget (fun n => ∃ m : Engine X A Q R (Fin n), Valid f B m) 0 ∧
      LeastBudget (fun n => Nonempty (Cover f B (Fin n))) 0 := by
  have machine : Engine X A Q R (Fin 0) := ⟨fun x => (empty x).elim, fun _ i => i, Fin.elim0⟩
  have c : Cover f B (Fin 0) :=
    ⟨fun _ _ => False, Fin.elim0, fun x => (empty x).elim, Fin.elim0, fun _ => Fin.elim0⟩
  exact ⟨⟨⟨machine, fun x => (empty x).elim⟩, fun _ _ => Nat.zero_le _⟩,
    ⟨⟨c⟩, fun _ _ => Nat.zero_le _⟩⟩

theorem singleton_minimum_is_future_rows (f : A → X → X) (obs : X → (q : Q) → R q) (x₀ : X)
    [Fintype (Rows f obs)] :
    LeastBudget (fun n => Nonempty (Cover f (fun x q r => r = obs x q) (Fin n)))
      (Fintype.card (Rows f obs)) := by
  apply (least_label_iff_least_cover _ _ x₀ _).mp
  refine ⟨⟨_, relabel_valid _ _ _ (exact_rows_attain f obs) (Fintype.equivFin (Rows f obs))⟩, ?_⟩
  intro n ⟨m, hm⟩
  obtain ⟨e⟩ := exact_rows_inject f obs m hm
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ e.injective

end GSD29.StableLabelBudget
