import Lean

/- Canonical T031's curve and singleton clauses. Each raw state is
   (index,status); true is unreset and false is reset. No external clock. -/
namespace GSD25.SynchronizedCurve

abbrev State (n : Nat) := Fin n × Bool
abbrev Cmd (n : Nat) := Option (Fin n)
abbrev Counts (n : Nat) := Fin n → Bool → Nat
def menu {n} (aug : Bool) (cmd : Cmd n) := cmd.isSome = true ∨ aug = true

def hit {n} (cmd : Cmd n) (i : Fin n) : Bool :=
  match cmd with
  | none => true
  | some j => decide (j = i)

def applyOne {n} (cmd : Cmd n) (s : State n) : State n :=
  (s.1, if hit cmd s.1 then false else s.2)

private theorem preserves_index {n} (cmd : Cmd n) (s : State n) :
    (applyOne cmd s).1 = s.1 := rfl

private theorem incoming_index {n} (cmd : Cmd n) {s t : State n} (e : applyOne cmd s = t) :
    s.1 = t.1 := (preserves_index cmd s).symm.trans (congrArg Prod.fst e)

def row {n} (cmd : Cmd n) (w : Counts n) (i : Fin n) (status : Bool) : Nat :=
  (if (applyOne cmd (i,false)).2 = status then w i false else 0) +
  (if (applyOne cmd (i,true)).2 = status then w i true else 0)

theorem predecessor_rows {n} (cmd : Cmd n) (w : Counts n) (i : Fin n) :
    (row cmd w i false = w i false + (if hit cmd i then w i true else 0)) ∧
    (row cmd w i true = if hit cmd i then 0 else w i true) := by
  cases h : hit cmd i <;> simp [row,applyOne,h]

def Stage {n} (aug : Bool) (w v : Counts n) : Prop :=
  (∀ i b, w i b ≤ v i b) ∧
  (∀ cmd, menu aug cmd → ∀ i b, row cmd w i b ≤ v i b) ∧
  ∀ i b, v i b = w i b ∨ ∃ cmd, menu aug cmd ∧ v i b = row cmd w i b

def Evolution {n} (aug : Bool) (count : Nat → Counts n) : Prop :=
  (∀ i b, count 0 i b = 1) ∧ (∀ h, Stage aug (count h) (count (h+1)))

theorem stage_exact {n} {aug} {w v : Counts n} (stage : Stage aug w v) (i : Fin n) :
    v i false = w i false + w i true ∧ v i true = w i true := by
  constructor
  · apply Nat.le_antisymm
    · obtain e | ⟨cmd,_,e⟩ := stage.2.2 i false
      · rw [e]; exact Nat.le_add_right ..
      · rw [e,(predecessor_rows cmd w i).1]
        cases hit cmd i <;> simp
        exact Nat.le_add_right ..
    · have for_i := stage.2.1 (some i) (Or.inl rfl) i false
      rw [(predecessor_rows _ _ _).1] at for_i
      simpa [hit] using for_i
  · apply Nat.le_antisymm _ (stage.1 i true)
    obtain e | ⟨cmd,_,e⟩ := stage.2.2 i true
    · rw [e]; exact Nat.le_refl _
    · rw [e,(predecessor_rows cmd w i).2]
      cases hit cmd i <;> simp

theorem coordinates {n} {aug} {count : Nat → Counts n} (e : Evolution aug count) (h) (i : Fin n) :
    count h i false = h+1 ∧ count h i true = 1 := by
  induction h with
  | zero => exact ⟨e.1 i false,e.1 i true⟩
  | succ h ih =>
    obtain ⟨f,t⟩ := stage_exact (e.2 h) i
    rw [ih.1, ih.2] at f
    rw [ih.2] at t
    exact ⟨f,t⟩

def sum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sum n (fun i => f i.succ)

def carrier {n} (w : Counts n) := sum n (fun i => w i false + w i true)

private theorem sum_const (n k : Nat) : sum n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum, ih, Nat.succ_mul, Nat.add_comm]

theorem graded_carrier_curve {n} {aug} {count : Nat → Counts n} (e : Evolution aug count) (h) :
    carrier (count h) = 2*n + n*h := by
  have form : (fun i => count h i false + count h i true) = (fun _ : Fin n => h+2) := by
    funext i
    rw [(coordinates e h i).1,(coordinates e h i).2]
  rw [carrier,form,sum_const,Nat.mul_add,Nat.mul_comm 2, Nat.add_comm]

theorem curve_attains (n : Nat) (aug : Bool) :
    Evolution (n:=n) aug (fun h _ b => if b then 1 else h+1) := by
  refine ⟨?_,fun h => ⟨?_,?_,?_⟩⟩
  · intro i b; cases b <;> rfl
  · intro i b; cases b <;> simp [Nat.le_succ]
  · intro cmd _ i b
    cases b with
    | false =>
      rw [(predecessor_rows cmd _ i).1]
      cases hit cmd i <;> simp [Nat.le_succ]
    | true =>
      rw [(predecessor_rows cmd _ i).2]
      cases hit cmd i <;> simp
  · intro i b
    cases b
    · exact Or.inr ⟨some i,Or.inl rfl,by simp [(predecessor_rows _ _ i).1,hit]⟩
    · exact Or.inl rfl

/-- Applying a word resets exactly the indices hit by at least one command. -/
def run {n} (w : List (Cmd n)) (s : State n) : State n :=
  (s.1, if w.any (fun cmd => hit cmd s.1) then false else s.2)

theorem apply_word_cons {n} (cmd : Cmd n) (w : List (Cmd n)) (s : State n) :
    run (cmd::w) s = run w (applyOne cmd s) := by
  cases h : hit cmd s.1 <;> cases g : w.any (fun cmd => hit cmd s.1) <;>
    simp [run, applyOne, List.any, h, g]

private def sweep : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (sweep n).map Fin.succ

private theorem in_sweep {n : Nat} (i : Fin n) : i ∈ sweep n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain e | ⟨j,e⟩ := Fin.eq_zero_or_eq_succ i
    · subst i; simp [sweep]
    · subst i
      unfold sweep
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem Fin.succ (ih j))

def expand {n} : List (Cmd n) → List (Cmd n)
  | [] => []
  | some i :: w => some i :: expand w
  | none :: w => (sweep n).map some ++ expand w

def legal {n} (aug : Bool) (w : List (Cmd n)) := ∀ cmd, cmd ∈ w → menu aug cmd

private theorem sweep_any {n} (i : Fin n) :
    ((sweep n).map some).any (fun cmd => hit cmd i) = true := by
  apply List.any_eq_true.mpr
  exact ⟨some i,List.mem_map_of_mem some (in_sweep i),by simp [hit]⟩

private theorem any_append {X : Type} (p : X → Bool) (l r : List X) :
    (l ++ r).any p = (l.any p || r.any p) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.any, ih, Bool.or_assoc]

private theorem mem_append {X : Type} (x : X) (l r : List X) :
    x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, or_assoc]

private theorem expand_any {n} (i : Fin n) (w : List (Cmd n)) :
    (expand w).any (fun cmd => hit cmd i) = w.any (fun cmd => hit cmd i) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => rw [expand, any_append, sweep_any]; rfl
    | some j => simp [expand, List.any, ih]

private theorem expand_legal {n} (w : List (Cmd n)) : legal false (expand w) := by
  induction w with
  | nil => intro cmd h; cases h
  | cons a w ih =>
    intro cmd mem
    cases a with
    | none =>
      rw [expand,mem_append] at mem
      cases mem with
      | inl l =>
        obtain ⟨i,_,h⟩ := List.mem_map.mp l
        subst cmd; exact Or.inl rfl
      | inr r => exact ih cmd r
    | some i =>
      rw [expand,List.mem_cons] at mem
      cases mem with
      | inl e => subst cmd; exact Or.inl rfl
      | inr r => exact ih cmd r

theorem same_transformations {n} (f : State n → State n) :
    (∃ w, legal false w ∧ run w = f) ↔ (∃ w, legal true w ∧ run w = f) := by
  constructor
  · rintro ⟨w,_,eq⟩
    exact ⟨w,fun _ _ => Or.inr rfl,eq⟩
  · rintro ⟨w,_,eq⟩
    refine ⟨expand w, expand_legal w,?_⟩
    rw [← eq]
    funext s
    simp [run, expand_any]

def Reachable {n} (aug : Bool) (s t : State n) := ∃ w, legal aug w ∧ run w s = t

def Shortest {n} (aug : Bool) (s t : State n) (k : Nat) :=
  (∃ w, legal aug w ∧ run w s = t ∧ w.length = k) ∧
  ∀ w, legal aug w → run w s = t → k ≤ w.length

theorem singleton_reachable {n} (aug : Bool) (s t : State n) :
    Reachable aug s t ↔ t = s ∨ t = (s.1,false) := by
  constructor
  · rintro ⟨w,_,rfl⟩
    cases h : w.any (fun cmd => hit cmd s.1) <;> simp [run,h]
  · intro h
    cases h with
    | inl e =>
      refine ⟨[],?_,?_⟩
      · intro cmd mem; cases mem
      · rw [e]; cases s; rfl
    | inr e =>
      refine ⟨[some s.1],?_,?_⟩
      · intro cmd mem
        simp at mem; subst cmd; exact Or.inl rfl
      · rw [e]; simp [run,List.any,hit]

theorem singleton_shortest {n} (aug : Bool) (s t : State n) (reach : Reachable aug s t) :
    Shortest aug s t (if s = t then 0 else 1) := by
  rcases Decidable.em (s = t) with eq | ne
  · rw [if_pos eq]
    refine ⟨⟨[],?_,?_,rfl⟩,fun w _ _ => Nat.zero_le _⟩
    · intro cmd mem; cases mem
    · rw [← eq]; cases s; rfl
  · rw [if_neg ne]
    obtain h | h := (singleton_reachable aug s t).mp reach
    · exact False.elim (ne h.symm)
    · refine ⟨⟨[some s.1],?_,?_,rfl⟩,?_⟩
      · intro cmd mem; simp at mem; subst cmd; exact Or.inl rfl
      · rw [h]; simp [run,List.any,hit]
      · intro w _ hw
        cases w with
        | nil =>
          have ee : run [] s = s := by cases s; rfl
          rw [ee] at hw; exact False.elim (ne hw)
        | cons a w => simp
end GSD25.SynchronizedCurve
