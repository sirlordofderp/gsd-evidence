import Init.Data.List.Lemmas
import Init.Omega

namespace CSC23.LeadingZeroBasis

abbrev Word := List Bool

/-- The language {epsilon} union 0{0,1}*. -/
def accepted : Word → Prop
  | [] => True
  | b :: _ => b = false

theorem empty_accepted : accepted [] := True.intro

theorem append_accepted (u v : Word) (hu : accepted u) (hv : accepted v) :
    accepted (u ++ v) := by
  cases u with
  | nil => exact hv
  | cons _ _ => exact hu

def atom (w : Word) : Prop :=
  w ≠ [] ∧ accepted w ∧
    ¬ ∃ u v : Word, u ≠ [] ∧ v ≠ [] ∧ accepted u ∧ accepted v ∧ w = u ++ v

private theorem tailDecompose (t : Word) :
    (∃ n : Nat, t = List.replicate n true) ∨
    (∃ n : Nat, ∃ s : Word, t = List.replicate n true ++ false :: s) := by
  induction t with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons a t ih =>
    cases a with
    | false => exact Or.inr ⟨0,t,rfl⟩
    | true =>
      rcases ih with ⟨n,rfl⟩ | ⟨n,s,rfl⟩
      · exact Or.inl ⟨n+1,rfl⟩
      · exact Or.inr ⟨n+1,s,rfl⟩

private theorem trueTailNoZero (n : Nat) (u v : Word) :
    List.replicate n true ≠ u ++ false :: v := by
  induction u generalizing n with
  | nil =>
    cases n with
    | zero => intro h; contradiction
    | succ _ => intro h; change true :: List.replicate _ true = false :: v at h; exact Bool.noConfusion (List.cons.inj h).1
  | cons a u ih =>
    cases n with
    | zero => intro h; contradiction
    | succ n =>
      intro h
      exact ih n (List.cons.inj h).2

/-- The irreducibles are exactly 0 followed by an arbitrary run of ones. -/
theorem atoms_exact (w : Word) : atom w ↔ ∃ n : Nat, w = false :: List.replicate n true := by
  constructor
  · rintro ⟨hn,ha,hs⟩
    cases w with
    | nil => exact False.elim (hn rfl)
    | cons b t =>
      change b = false at ha
      subst b
      rcases tailDecompose t with ⟨n,rfl⟩ | ⟨n,s,rfl⟩
      · exact ⟨n,rfl⟩
      · exact False.elim (hs ⟨false :: List.replicate n true,false :: s,
          List.noConfusion,List.noConfusion,rfl,rfl,rfl⟩)
  · rintro ⟨n,rfl⟩
    refine ⟨List.noConfusion,rfl,?_⟩
    rintro ⟨u,v,hu,hv,hau,hav,h⟩
    cases u with
    | nil => exact hu rfl
    | cons a u =>
      cases v with
      | nil => exact hv rfl
      | cons b v =>
        change b = false at hav
        subst b
        exact trueTailNoZero n u v (List.cons.inj h).2

/-- Literal concatenation from a listed dictionary, permitting empty entries. -/
inductive Generated (D : List Word) : Word → Prop
  | empty : Generated D []
  | append (u v : Word) : u ∈ D → Generated D v → Generated D (u ++ v)

private theorem atom_in_dictionary {D : List Word} {w : Word}
    (sound : ∀ v, Generated D v → accepted v) (h : Generated D w)
    (ha : atom w) : w ∈ D := by
  induction h with
  | empty => exact False.elim (ha.1 rfl)
  | append u v hu hv ih =>
    cases u with
    | nil => exact ih ha
    | cons a u =>
      cases v with
      | nil => simpa using hu
      | cons b v =>
        have hU := sound (a :: u) (by simpa using Generated.append (a :: u) [] hu Generated.empty)
        exact False.elim (ha.2.2 ⟨a::u,b::v,List.noConfusion,List.noConfusion,
          hU,sound _ hv,rfl⟩)

private def maxLength : List Word → Nat
  | [] => 0
  | x :: xs => max x.length (maxLength xs)

private theorem bound {D : List Word} {w : Word} (hw : w ∈ D) : w.length ≤ maxLength D := by
  induction D with
  | nil => cases hw
  | cons u us ih =>
    rcases List.mem_cons.mp hw with rfl | hv
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hv) (Nat.le_max_right _ _)

private theorem replicateLen (n : Nat) : (List.replicate n true).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate,ih]

/-- Every literal finite dictionary misses a required irreducible or accepts an extra word. -/
theorem no_finite_dictionary : ¬ ∃ D : List Word, ∀ w, accepted w ↔ Generated D w := by
  rintro ⟨D,h⟩
  let w := false :: List.replicate (maxLength D) true
  have ha : atom w := (atoms_exact w).mpr ⟨maxLength D,rfl⟩
  have hm := atom_in_dictionary (fun _ hv => (h _).mpr hv) ((h w).mp ha.2.1) ha
  have hb := bound hm
  change (false :: List.replicate (maxLength D) true).length ≤ maxLength D at hb
  rw [List.length_cons, replicateLen] at hb
  omega

/-- The start and live states accept, while dead rejects. -/
inductive State | start | live | dead
  deriving DecidableEq

def step : State → Bool → State
  | .start, false => .live
  | .start, true => .dead
  | .live, _ => .live
  | .dead, _ => .dead

def run (s : State) : Word → State
  | [] => s
  | a :: w => run (step s a) w

def answer : State → Prop
  | .start | .live => True
  | .dead => False

theorem three_state_model (w : Word) : answer (run .start w) ↔ accepted w := by
  have live (v : Word) : run .live v = .live := by
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  have dead (v : Word) : run .dead v = .dead := by
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases w with
  | nil => exact Iff.rfl
  | cons b v =>
    cases b <;> simp [run,step,answer,accepted,live,dead]

end CSC23.LeadingZeroBasis
