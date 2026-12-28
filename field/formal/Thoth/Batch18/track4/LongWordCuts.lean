import Mathlib.Data.List.Basic
namespace CSC18.LongWordCuts

abbrev Word (A : Type) := List A
abbrev Language (A : Type) := Word A → Prop
inductive Generates {A : Type} (D : Language A) : Language A where
  | nil : Generates D []
  | cons {u v} : D u → Generates D v → Generates D (u ++ v)

variable {A : Type} {P D E N : Language A} {w : Word A}

private theorem one {s : Word A} (h : D s) : Generates D s := by
  simpa using (Generates.cons h (Generates.nil : Generates D []))

private theorem cat {u v : Word A} (a : Generates D u) (b : Generates D v) : Generates D (u ++ v) := by
  induction a with
  | nil => simpa using b
  | cons h _ ih => simpa only [List.append_assoc] using Generates.cons h ih

private theorem liftClosure (h : ∀ x, E x → Generates D x) (hw : Generates E w) : Generates D w := by
  induction hw with
  | nil => exact .nil
  | cons hx _ ih => exact cat (h _ hx) ih

theorem generated_iff_cut : Generates D w ↔
    ∃ parts : List (Word A), parts.join = w ∧ ∀ x ∈ parts, D x := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, by simp⟩
    | @cons u v hu _ ih =>
      obtain ⟨ps,rfl,hps⟩ := ih
      exact ⟨u :: ps,rfl,fun x hx => by
        rcases List.mem_cons.mp hx with rfl | t
        · exact hu
        · exact hps _ t⟩
  · rintro ⟨ps,rfl,hps⟩
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      exact .cons (hps p (by simp)) (ih (fun x hx => hps x (List.mem_cons_of_mem _ hx)))

def Legal (L : Nat) (x : Word A) := x ≠ [] ∧ x.length ≤ L
def Fits (L : Nat) (P N D : Language A) := (∀ x, D x → Legal L x) ∧
  (∀ x, P x → Generates D x) ∧ (∀ y, N y → ¬Generates D y)

-- The target itself is not subject to the generator-length bound.
theorem arbitrary_target_iff {L : Nat} (hp : ∀ x, P x → Legal L x) :
    (∃ D, Fits L P N D ∧ Generates D w) ↔
    ∃ ps : List (Word A), ps.join = w ∧ (∀ x ∈ ps, Legal L x) ∧
      ∀ y, N y → ¬Generates (fun x => P x ∨ x ∈ ps) y := by
  constructor
  · rintro ⟨D, hf, hw⟩
    obtain ⟨ps,eq,hps⟩ := generated_iff_cut.mp hw
    refine ⟨ps,eq,fun x hx => hf.1 x (hps _ hx), ?_⟩
    intro y hy hg
    exact hf.2.2 y hy (liftClosure (fun x h => h.elim (hf.2.1 x) (fun hx => one (hps x hx))) hg)
  · rintro ⟨ps,eq,bound,avoid⟩
    refine ⟨fun x => P x ∨ x ∈ ps, ⟨fun x h => h.elim (hp x) (bound x),
      fun _ hx => one (Or.inl hx), avoid⟩, ?_⟩
    exact generated_iff_cut.mpr ⟨ps,eq,fun _ hx => Or.inr hx⟩

end CSC18.LongWordCuts
