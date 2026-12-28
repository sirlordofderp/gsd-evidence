import Mathlib.Tactic

namespace GSD07.Peak
variable {A Q J : Type} [SemilatticeSup J] [OrderBot J]
def execute (q₀ : Q) (step : Q → A → Q) (cost : Q → A → J) :
    List A → Q × J
  | [] => (q₀,⊥)
  | a::u => let z := execute q₀ step cost u; (step z.1 a,z.2 ⊔ cost z.1 a)

/-- Newest letter is at the head. A coding labels all prefixes by classes;
right stability and one common admissible grade per class/symbol suffice.
State count is the number of labels for a surjective coding. -/
theorem realizes_partition_iff (F : List A → J) (empty : F []=⊥)
    (code : List A → Q) (onto : Function.Surjective code) :
    (∃ step cost, ∀ w, execute (code []) step cost w = (code w,F w)) ↔
    (∀ u v, code u=code v → ∀ a, code (a::u)=code (a::v)) ∧
    (∀ q a, ∃ e, ∀ u, code u=q → F u ⊔ e = F (a::u)) := by
  classical
  constructor
  · rintro ⟨s,c,h⟩
    have k (u : List A) (a : A) :
        (s (code u) a,F u ⊔ c (code u) a) = (code (a::u),F (a::u)) := by
      simpa [execute,h u] using h (a::u)
    constructor
    · intro u v huv a
      have hi := congrArg Prod.fst (k u a)
      have hj := congrArg Prod.fst (k v a)
      dsimp at hi hj; rw [←hi,←hj,huv]
    · intro q a; refine ⟨c q a,?_⟩
      intro u hu; subst q; exact congrArg Prod.snd (k u a)
  · rintro ⟨h,w⟩
    let rep (q : Q) := (onto q).choose
    let s (q : Q) (a : A) := code (a :: rep q)
    let c (q : Q) (a : A) := (w q a).choose
    refine ⟨s,c,?_⟩
    intro u
    induction u with
    | nil => simp [execute,empty]
    | cons a u hu =>
      simp only [execute,hu]
      exact Prod.ext (h _ _ (onto (code u)).choose_spec a)
        ((w (code u) a).choose_spec u rfl)
end GSD07.Peak
