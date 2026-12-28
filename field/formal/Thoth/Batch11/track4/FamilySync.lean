namespace CSC11.FamilySync
variable {A S I : Type}
def run (d : S → A → S) (s : S) : List A → S
  | [] => s
  | a::w => run d (d s a) w
def sync (d : S → A → S) (w : List A) := ∀ x y, run d x w = run d y w
theorem append_run (d : S → A → S) (x : S) (u v : List A) :
    run d x (u++v) = run d (run d x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (d x a)
theorem append_either (d : S → A → S) (u v : List A) :
    sync d u ∨ sync d v → sync d (u++v) := by
  intro h x y
  simp only [append_run]
  cases h with
  | inl hu => rw [hu x y]
  | inr hv => apply hv
theorem common_word (D : I → S → A → S) (models : List I)
    (h : ∀ i ∈ models, ∃ w, sync (D i) w) :
    ∃ w, ∀ i ∈ models, sync (D i) w := by
  induction models with
  | nil => exact ⟨[], by simp⟩
  | cons k ks ih =>
    obtain ⟨u,hu⟩ := h k (by simp)
    obtain ⟨v,hv⟩ := ih (by intro i hi; exact h i (by simp [hi]))
    refine ⟨u++v, ?_⟩
    intro i hi
    cases List.mem_cons.mp hi with
    | inl eqk => subst i; exact append_either _ _ _ (Or.inl hu)
    | inr hik => exact append_either _ _ _ (Or.inr (hv i hik))
def firstD (s a : Bool) := if a then !s else false
def secondD (s a : Bool) := if a then false else !s
theorem two_model_witness :
    sync firstD [false] ∧ sync secondD [true] ∧
    (∀ a : Bool, ¬ (sync firstD [a] ∧ sync secondD [a])) ∧
    sync firstD [false,true] ∧ sync secondD [false,true] := by
  refine ⟨by intro _ _; rfl, by intro _ _; rfl, ?_, by intro _ _; rfl, by intro _ _; rfl⟩
  intro a h
  cases a with
  | false => exact Bool.noConfusion (h.2 true false)
  | true => exact Bool.noConfusion (h.1 true false)
end CSC11.FamilySync
