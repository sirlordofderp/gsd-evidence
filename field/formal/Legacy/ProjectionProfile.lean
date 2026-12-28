namespace UCFH.ProjectionProfile

universe u
abbrev World (I : Type u) := I → Bool
abbrev Scope (I : Type u) := I → Prop
abbrev Record (I : Type u) := World I → Prop

variable {I : Type u}

def unionScope (A B : Scope I) : Scope I := fun i => A i ∨ B i

def agreesOn (A : Scope I) (x p : World I) : Prop :=
  ∀ i, A i → x i = p i

def feasible (C : Record I) (A : Scope I) (p : World I) : Prop :=
  ∃ x, C x ∧ agreesOn A x p

def condition (C : Record I) (B : Scope I) (b : World I) : Record I :=
  fun x => C x ∧ agreesOn B x b

theorem condition_projection (C : Record I) (A B : Scope I) (p b : World I) :
    feasible (condition C B b) A p ↔
      ∃ q, agreesOn A q p ∧ agreesOn B q b ∧ feasible C (unionScope A B) q := by
  constructor
  · rintro ⟨x, ⟨hc, hb⟩, ha⟩
    exact ⟨x, ha, hb, x, hc, fun i _ => rfl⟩
  · rintro ⟨q, hqa, hqb, x, hc, hq⟩
    refine ⟨x, ⟨hc, ?_⟩, ?_⟩
    · intro i hi
      exact (hq i (Or.inr hi)).trans (hqb i hi)
    · intro i hi
      exact (hq i (Or.inl hi)).trans (hqa i hi)

theorem profile_update_sufficient (C D : Record I) (A B : Scope I)
    (h : ∀ q, feasible C (unionScope A B) q ↔ feasible D (unionScope A B) q)
    (p b : World I) :
    feasible (condition C B b) A p ↔ feasible (condition D B b) A p := by
  rw [condition_projection, condition_projection]
  constructor
  · rintro ⟨q, ha, hb, hq⟩
    exact ⟨q, ha, hb, (h q).mp hq⟩
  · rintro ⟨q, ha, hb, hq⟩
    exact ⟨q, ha, hb, (h q).mpr hq⟩

theorem split_recovers_projection (C : Record I) (A B : Scope I) (q : World I) :
    feasible C (unionScope A B) q ↔ feasible (condition C B q) A q := by
  constructor
  · rintro ⟨x,hc,hq⟩
    exact ⟨x, ⟨hc, fun i hi => hq i (Or.inr hi)⟩, fun i hi => hq i (Or.inl hi)⟩
  · rintro ⟨x,⟨hc,hb⟩,ha⟩
    refine ⟨x,hc,?_⟩
    intro i hi
    cases hi with
    | inl h => exact ha i h
    | inr h => exact hb i h

theorem profile_update_necessary (C D : Record I) (A B : Scope I)
    (h : ∀ p b : World I,
      feasible (condition C B b) A p ↔ feasible (condition D B b) A p)
    (q : World I) :
    feasible C (unionScope A B) q ↔ feasible D (unionScope A B) q := by
  exact (split_recovers_projection C A B q).trans
    ((h q q).trans (split_recovers_projection D A B q).symm)

theorem exact_scope_equivalence (C D : Record I) (A B : Scope I) :
    (∀ q, feasible C (unionScope A B) q ↔ feasible D (unionScope A B) q) ↔
    (∀ p b, feasible (condition C B b) A p ↔ feasible (condition D B b) A p) := by
  constructor
  · intro h p b
    exact profile_update_sufficient C D A B h p b
  · intro h q
    exact profile_update_necessary C D A B h q

#print axioms condition_projection
#print axioms profile_update_sufficient
#print axioms split_recovers_projection
#print axioms profile_update_necessary
#print axioms exact_scope_equivalence

end UCFH.ProjectionProfile
