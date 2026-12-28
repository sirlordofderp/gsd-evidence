import Mathlib.Data.ENNReal.Real
import Mathlib.Algebra.Group.Submonoid.Pointwise

/-! Named actions, common words, and cycle access. Source: v010 atlas BRG-008–010. -/
namespace GSD28.NamedPaths

variable {A X Y : Type}

def run (T : A → X → X) (x : X) : List A → X
  | [] => x
  | a :: w => run T (T a x) w

theorem run_append (T : A → X → X) (x : X) (u v : List A) :
    run T x (u ++ v) = run T (run T x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a _u ih => exact ih (T a x)

theorem run_commutes (T : A → X → X) (S : A → Y → Y) (q : X → Y)
    (h : ∀ a x, q (T a x) = S a (q x)) (x : X) (w : List A) :
    q (run T x w) = run S (q x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact (ih (T a x)).trans (congrArg (fun y => run S y w) (h a x))

theorem all_lifts (T : A → X → X) (S : A → Y → Y) (q : X → Y)
    (h : ∀ a x, q (T a x) = S a (q x)) (x : X) (y : Y) (w : List A) :
    (∀ z, q z = q x → q (run T z w) = y) ↔ run S (q x) w = y := by
  constructor
  · intro e
    exact (run_commutes T S q h x w).symm.trans (e x rfl)
  · intro e z eq
    rw [run_commutes T S q h, eq, e]

/-- Same word on every coordinate, including for infinite index sets. -/
theorem tuple_lift {I : Type} (T : A → X → X) (S : A → Y → Y) (q : X → Y)
    (h : ∀ a x, q (T a x) = S a (q x)) (x : I → X) (v : I → Y) (w : List A) :
    (∀ i, q (run T (x i) w) = v i) ↔ (∀ i, run S (q (x i)) w = v i) := by
  simp only [run_commutes T S q h]

/-- Optional cost statistic, identical on equal sets; includes infimum and
attained minimum with a stipulated empty-set convention. No minimizer assumed. -/
theorem quotient_cost {C D : Type} (T : A → X → X) (S : A → Y → Y) (q : X → Y)
    (h : ∀ a x, q (T a x) = S a (q x)) (price : List A → C)
    (agg : (C → Prop) → D) (x : X) (y : Y) :
    agg (fun c => ∃ w, q (run T x w) = y ∧ price w = c) =
      agg (fun c => ∃ w, run S (q x) w = y ∧ price w = c) := by
  simp only [run_commutes T S q h]

theorem tuple_quotient_cost {I C D : Type} (T : A → X → X) (S : A → Y → Y) (q : X → Y)
    (h : ∀ a x, q (T a x) = S a (q x)) (price : List A → C)
    (agg : (C → Prop) → D) (x : I → X) (y : I → Y) :
    agg (fun c => ∃ w, (∀ i, q (run T (x i) w) = y i) ∧ price w = c) =
      agg (fun c => ∃ w, (∀ i, run S (q (x i)) w = y i) ∧ price w = c) := by
  simp only [run_commutes T S q h]

/-- The cycle has n+3 states, uniformly covering all sizes of at least three. -/
def cycleShift {n : Nat} (k : Nat) (x : Fin (n+3)) : Fin (n+3) :=
  ⟨(x.val+k) % (n+3), Nat.mod_lt _ (by omega)⟩

def singles {n : Nat} (_ : Unit) : Fin (n+3) → Fin (n+3) := cycleShift 1
def shifts {n : Nat} (a : Fin (n+2)) : Fin (n+3) → Fin (n+3) := cycleShift (a.val+1)
def shiftSum {n : Nat} : List (Fin (n+2)) → Nat
  | [] => 0
  | a :: w => (a.val+1) + shiftSum w

theorem shift_zero {n : Nat} (x : Fin (n+3)) : cycleShift 0 x = x := by
  apply Fin.ext
  simp [cycleShift, Nat.mod_eq_of_lt x.isLt]

theorem shift_add {n : Nat} (x : Fin (n+3)) (u v : Nat) :
    cycleShift v (cycleShift u x) = cycleShift (u+v) x := by
  apply Fin.ext
  simp [cycleShift, Nat.add_assoc]

theorem single_word {n : Nat} (x : Fin (n+3)) (w : List Unit) :
    run singles x w = cycleShift w.length x := by
  induction w generalizing x with
  | nil => exact (shift_zero x).symm
  | cons _a w ih =>
    change run singles (cycleShift 1 x) w = cycleShift (w.length+1) x
    rw [ih, shift_add, Nat.add_comm 1]

theorem multi_word {n : Nat} (x : Fin (n+3)) (w : List (Fin (n+2))) :
    run shifts x w = cycleShift (shiftSum w) x := by
  induction w generalizing x with
  | nil => exact (shift_zero x).symm
  | cons a w ih => exact (ih (shifts a x)).trans (shift_add x _ _)

theorem single_realizes {n : Nat} (k : Nat) :
    ∃ w : List Unit, w.length = k ∧ (∀ x : Fin (n+3), run singles x w = cycleShift k x) := by
  refine ⟨List.replicate k (), ?_, ?_⟩
  · simp
  · intro x
    simp [single_word]

theorem multi_realizes {n : Nat} (k : Nat) :
    ∃ w : List (Fin (n+2)), w.length ≤ 1 ∧ ∀ x, run shifts x w = cycleShift k x := by
  let r := k % (n+3)
  have hr : r < n+3 := Nat.mod_lt _ (by omega)
  have modEq (x : Fin (n+3)) : cycleShift r x = cycleShift k x := by
    apply Fin.ext
    exact Nat.add_mod_mod _ _ _
  by_cases z : r = 0
  · refine ⟨[], by simp, fun x => ?_⟩
    change x = cycleShift k x
    rw [← modEq, z, shift_zero]
  · let a : Fin (n+2) := ⟨r-1, by omega⟩
    refine ⟨[a], by simp, fun x => ?_⟩
    change cycleShift (r-1+1) x = cycleShift k x
    rw [show r-1+1 = r by omega, modEq]

/-- Equality is of induced functions on the whole cycle, not just orbits. -/
theorem same_closure {n : Nat} (f : Fin (n+3) → Fin (n+3)) :
    (∃ w, ∀ x, run singles x w = f x) ↔ (∃ v, ∀ x, run shifts x v = f x) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, _, hv⟩ := multi_realizes (n:=n) w.length
    exact ⟨v, fun x => (hv x).trans ((single_word x w).symm.trans (hw x))⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, _, hw⟩ := single_realizes (n:=n) (shiftSum v)
    exact ⟨w, fun x => (hw x).trans ((multi_word x v).symm.trans (hv x))⟩

theorem offset_to_target {n : Nat} (x y : Fin (n+3)) :
    ∃ k ≤ n+2, cycleShift k x = y := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases h : x.val ≤ y.val
  · refine ⟨y.val-x.val, by omega, Fin.ext ?_⟩
    change (x.val + (y.val - x.val)) % (n+3) = y.val
    rw [show x.val + (y.val - x.val) = y.val by omega, Nat.mod_eq_of_lt hy]
  · refine ⟨(n+3-x.val)+y.val, by omega, Fin.ext ?_⟩
    change (x.val+((n+3-x.val)+y.val)) % (n+3) = y.val
    rw [show x.val+((n+3-x.val)+y.val) = y.val + (n+3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- Every pair has some word within D; at least one pair needs at least D.
Unit price per letter, so this is exactly the directed graph diameter. -/
def ExactDiam {X A : Type} (T : A → X → X) (D : Nat) : Prop :=
  (∀ x y, ∃ w, w.length ≤ D ∧ run T x w = y) ∧
  (∃ x y, ∀ w, run T x w = y → D ≤ w.length)

theorem cycle_diameters (n : Nat) :
    ExactDiam (@singles n) (n+2) ∧ ExactDiam (@shifts n) 1 := by
  let s : Fin (n+3) := ⟨0, by omega⟩
  let t : Fin (n+3) := ⟨n+2, by omega⟩
  constructor
  · constructor
    · intro x y
      obtain ⟨k,hk,eq⟩ := offset_to_target x y
      obtain ⟨w,hw,h⟩ := single_realizes (n:=n) k
      exact ⟨w,hw ▸ hk,(h x).trans eq⟩
    · refine ⟨s,t,?_⟩
      intro w eq
      rw [single_word] at eq
      have h := congrArg Fin.val eq
      change (0+w.length)%(n+3) = n+2 at h
      simp only [Nat.zero_add] at h
      by_cases hlt : w.length < n+3
      · rw [Nat.mod_eq_of_lt hlt] at h
        omega
      · omega
  · constructor
    · intro x y
      obtain ⟨k,_,eq⟩ := offset_to_target x y
      obtain ⟨w,hw,h⟩ := multi_realizes (n:=n) k
      exact ⟨w,hw,(h x).trans eq⟩
    · refine ⟨s,t,?_⟩
      intro w eq
      cases w with
      | nil =>
        have h := congrArg Fin.val eq
        change 0=n+2 at h
        omega
      | cons => simp

open scoped NNReal ENNReal

def cost (p : A → ℝ≥0) : List A → ℝ≥0
  | [] => 0
  | a :: w => p a + cost p w

noncomputable def dist (T : A → X → X) (p : A → ℝ≥0) (x y : X) : ℝ≥0∞ :=
  ⨅ w : {w : List A // run T x w = y}, (cost p w.val : ℝ≥0∞)

theorem cost_append (p : A → ℝ≥0) (v w : List A) : cost p (v++w) = cost p v + cost p w := by
  induction v with
  | nil => simp [cost]
  | cons a v ih => simp [cost, ih, add_assoc]

theorem dist_le_cost (T : A → X → X) (p : A → ℝ≥0) (x : X) (w : List A) :
    dist T p x (run T x w) ≤ (cost p w : ℝ≥0∞) :=
  iInf_le (fun v : {v : List A // run T x v = run T x w} => (cost p v.val : ℝ≥0∞)) ⟨w,rfl⟩

theorem dist_self (T : A → X → X) (p : A → ℝ≥0) (x : X) : dist T p x x = 0 :=
  le_antisymm (dist_le_cost T p x []) bot_le

theorem dist_primitive (T : A → X → X) (p : A → ℝ≥0) (x : X) (a : A) :
    dist T p x (T a x) ≤ (p a : ℝ≥0∞) := by
  simpa [cost,run] using dist_le_cost T p x [a]

theorem dist_triangle (T : A → X → X) (p : A → ℝ≥0) (x y z : X) :
    dist T p x z ≤ dist T p x y + dist T p y z := by
  unfold dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun u => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun v => ?_
  have hit : run T x (u.val++v.val) = z := by rw [run_append, u.property, v.property]
  refine le_trans (iInf_le _ (⟨u.val++v.val, hit⟩ : {w : List A // run T x w = z})) ?_
  simp [cost_append]

theorem dist_maximal (T : A → X → X) (p : A → ℝ≥0) (d : X → X → ℝ≥0∞)
    (id0 : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (edge : ∀ x a, d x (T a x) ≤ (p a : ℝ≥0∞)) (x y : X) : d x y ≤ dist T p x y := by
  apply le_iInf
  rintro ⟨w, hw⟩
  subst y
  induction w generalizing x with
  | nil => simp [run,cost,id0]
  | cons a w ih =>
    change d x (run T (T a x) w) ≤ ((p a + cost p w : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_add]
    exact (tri _ (T a x) _).trans (add_le_add (edge x a) (ih (T a x)))

theorem dist_finite_iff (T : A → X → X) (p : A → ℝ≥0) (x y : X) :
    dist T p x y < ⊤ ↔ ∃ w, run T x w = y := by
  constructor
  · intro h
    by_contra no
    haveI : IsEmpty {w : List A // run T x w = y} := ⟨fun w => no ⟨w.val, w.property⟩⟩
    simp [dist, iInf_of_empty] at h
  · rintro ⟨w,rfl⟩
    exact lt_of_le_of_lt (dist_le_cost T p x w) ENNReal.coe_lt_top

/-- Attainment is not an infimum assumption: the additive monoid generated by
finitely many nonnegative real weights is partially well-ordered. Hence every
nonempty set of attainable path costs has a least member, even with zero prices. -/
theorem dist_attained [Finite A] (T : A → X → X) (p : A → ℝ≥0) (x y : X)
    (access : ∃ w, run T x w = y) :
    ∃ w, run T x w = y ∧ (cost p w : ℝ≥0∞) = dist T p x y := by
  let S : Set ℝ≥0 := {c | ∃ w, run T x w = y ∧ cost p w = c}
  have hin (w : List A) : cost p w ∈ AddSubmonoid.closure (Set.range p) := by
    induction w with
    | nil => exact (AddSubmonoid.closure _).zero_mem
    | cons a w ih => exact (AddSubmonoid.closure _).add_mem (AddSubmonoid.subset_closure ⟨a,rfl⟩) ih
  have hpwo : (↑(AddSubmonoid.closure (Set.range p)) : Set ℝ≥0).IsPWO :=
    ((Set.finite_range p).isPWO).addSubmonoid_closure (fun _ _ => zero_le _)
  have wf : S.IsWF := (hpwo.mono (by rintro _ ⟨v,_,rfl⟩; exact hin v : S ⊆ _)).isWF
  obtain ⟨v,hv⟩ := access
  have ne : S.Nonempty := ⟨_,v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := wf.min_mem ne
  refine ⟨w,hw,le_antisymm ?_ ?_⟩
  · apply le_iInf
    intro v
    apply ENNReal.coe_le_coe.mpr
    rw [he]
    exact wf.min_le ne ⟨v.val,v.property,rfl⟩
  · rw [←hw]
    exact dist_le_cost T p x w


/-- A shortest distinguishing experiment is a path to an unequal-output target
in the synchronized pair action; one does not take separate words on the ports. -/
theorem separation_pair_target {O : Type} (T : A → X → X) (obs : X → O)
    (x z : X) (p : A → ℝ≥0) :
    (⨅ w : {w : List A // obs (run T x w) ≠ obs (run T z w)}, (cost p w.val : ℝ≥0∞)) =
    ⨅ w : {w : List A // let yz := run (fun a (u : X × X) => (T a u.1,T a u.2)) (x,z) w;
                           obs yz.1 ≠ obs yz.2}, (cost p w.val : ℝ≥0∞) := by
  have h (w : List A) (u : X × X) :
      run (fun a (v : X × X) => (T a v.1, T a v.2)) u w = (run T u.1 w,run T u.2 w) := by
    induction w generalizing u with
    | nil => rfl
    | cons a _w ih => exact ih (T a u.1, T a u.2)
  apply le_antisymm
  · apply le_iInf
    intro v
    have ok := v.property
    simp only [h] at ok
    exact iInf_le _ (⟨v.val,ok⟩ : {w : List A // obs (run T x w) ≠ obs (run T z w)})
  · apply le_iInf
    intro v
    have ok := v.property
    let u : {w : List A // let yz := run (fun a (b : X × X) => (T a b.1,T a b.2)) (x,z) w;
                           obs yz.1 ≠ obs yz.2} := ⟨v.val,by simpa only [h] using ok⟩
    exact iInf_le _ u

/-- One- versus two-name presentation of the very same unit-cost controller.
The attainable cost sets agree globally even though the name types differ. -/
theorem duplicate_names {T : X → X} (x y : X) (k : Nat) :
    (∃ w : List Unit, w.length = k ∧ run (fun _ => T) x w = y) ↔
    (∃ w : List Bool, w.length = k ∧ run (fun _ => T) x w = y) := by
  have erase {B C : Type} (f : B → C) (w : List B) (z : X) :
      run (fun _ => T) z (w.map f) = run (fun _ => T) z w := by
    induction w generalizing z with
    | nil => rfl
    | cons _ _ ih => exact ih (T z)
  constructor
  · rintro ⟨w,h,e⟩
    exact ⟨w.map (fun _ => true), by simpa using h,(erase _ _ _).trans e⟩
  · rintro ⟨w,h,e⟩
    exact ⟨w.map (fun _ => ()), by simpa using h,(erase _ _ _).trans e⟩

/-- Same reachability with different prices need not select the same minimizer.
Showing two legal same-target one-letter words reverse order, with zero attaining
the bottom in each experiment, suffices. -/
theorem reprice_changes_shortest :
    ∃ (T : Bool → Bool → Bool) (p q : Bool → ℝ≥0),
      run T false [true] = true ∧ run T false [false] = true ∧
      cost p [true] = 0 ∧ cost p [true] < cost p [false] ∧
      cost q [false] = 0 ∧ cost q [false] < cost q [true] := by
  refine ⟨fun _ x => !x,fun a => if a then 0 else 1,fun a => if a then 1 else 0,?_⟩
  simp [cost,run]

/-- Quotient lifting is not lifting to a preselected hidden point. -/
theorem hidden_target :
    run (fun (_ : Unit) (u : Unit) => u) () [] = () ∧
    ¬∃ w : List Unit, run (fun _ (b : Bool) => b) false w = true := by
  refine ⟨rfl,?_⟩
  have same (w : List Unit) : run (fun _ (b : Bool) => b) false w = false := by
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  rintro ⟨w,e⟩
  simp [same] at e

/-- With hidden-bit-dependent relabeling, the two visible one-step balls are
both the full bit set, but no one command reaches true from both lifts. -/
theorem unlabeled_ball_fails :
    let vis := fun (a h : Bool) => if h then !a else a
    (∀ h b, ∃ a, vis a h = b) ∧ ¬∃ a, ∀ h, vis a h = true := by
  decide

/-- Price depending on the lift changes the minimum to the same visible
target. The two hidden copies have the same deterministic named transition. -/
theorem hidden_price_fails :
    let T := fun (_ : Unit) (s : Bool × Bool) => (true,s.2)
    let price := fun (h : Bool) (w : List Unit) => w.length * (if h then 2 else 1)
    (∀ h : Bool, (run T (false,h) [()]).1 = true ∧ price h [()] = (if h then 2 else 1)) ∧
    (∀ (h : Bool) (w : List Unit), (run T (false,h) w).1 = true →
       (if h then 2 else 1) ≤ price h w) := by
  dsimp
  constructor
  · intro h
    cases h <;> decide
  · intro h w e
    cases w with
    | nil => contradiction
    | cons _ w => cases h <;> simp

/-- Any test of the induced global translation, including multisite comparisons
with identity readout, has the same eventual feasibility in the two menus. -/
theorem eventual_test (n : Nat) (P : (Fin (n+3) → Fin (n+3)) → Prop) :
    (∃ w, P (fun x => run singles x w)) ↔ (∃ v, P (fun x => run shifts x v)) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,h⟩ := (same_closure (fun x : Fin (n+3) => run singles x w)).1 ⟨w,fun _ => rfl⟩
    exact ⟨v,(funext h) ▸ hw⟩
  · rintro ⟨v,hv⟩
    obtain ⟨w,h⟩ := (same_closure (fun x : Fin (n+3) => run shifts x v)).2 ⟨v,fun _ => rfl⟩
    exact ⟨w,(funext h) ▸ hv⟩

end GSD28.NamedPaths
