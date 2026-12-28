import ProjectionProfile

namespace UCFH.ProjectionHistory
open UCFH.ProjectionProfile
universe u
variable {I : Type u}

def historyScope : List (Scope I) → Scope I
  | [] => fun _ => False
  | B :: Bs => unionScope B (historyScope Bs)

def historyCondition (C : Record I) : List (Scope I × World I) → Record I
  | [] => C
  | (B,b) :: hs => condition (historyCondition C hs) B b

def evidenceAgrees (hs : List (Scope I × World I)) (x : World I) : Prop :=
  ∀ e ∈ hs, agreesOn e.1 x e.2

theorem historyCondition_iff (C : Record I) (hs : List (Scope I × World I))
    (x : World I) :
    historyCondition C hs x ↔ C x ∧ evidenceAgrees hs x := by
  induction hs with
  | nil => simp [historyCondition, evidenceAgrees]
  | cons e es ih =>
    rcases e with ⟨B,b⟩
    simp only [historyCondition, condition, ih, evidenceAgrees, List.mem_cons,
      forall_eq_or_imp, Prod.fst, Prod.snd]
    exact ⟨fun ⟨⟨hc, ht⟩, hh⟩ => ⟨hc,hh,ht⟩,
      fun ⟨hc,hh,ht⟩ => ⟨⟨hc,ht⟩,hh⟩⟩

theorem historyScope_mem (Bs : List (Scope I)) (i : I) :
    historyScope Bs i ↔ ∃ B ∈ Bs, B i := by
  induction Bs with
  | nil => simp [historyScope]
  | cons B Bs ih =>
    simp only [historyScope, unionScope, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨D,hd,h⟩)
      · exact ⟨B, Or.inl rfl,h⟩
      · exact ⟨D, Or.inr hd,h⟩
    · rintro ⟨D,(rfl | hd),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨D,hd,h⟩

theorem matching_scope_preserves_evidence (hs : List (Scope I × World I))
    (x q : World I) (h : agreesOn (historyScope (hs.map Prod.fst)) x q)
    (hq : evidenceAgrees hs q) : evidenceAgrees hs x := by
  intro e he i hi
  have hs' : historyScope (hs.map Prod.fst) i :=
    (historyScope_mem _ _).mpr ⟨e.1, List.mem_map.mpr ⟨e,he,rfl⟩,hi⟩
  exact (h i hs').trans (hq e he i hi)

theorem history_query_projection (C : Record I) (A : Scope I)
    (hs : List (Scope I × World I)) (p : World I) :
    feasible (historyCondition C hs) A p ↔
      ∃ q, agreesOn A q p ∧ evidenceAgrees hs q ∧
        feasible C (unionScope A (historyScope (hs.map Prod.fst))) q := by
  constructor
  · rintro ⟨x,hc,hx⟩
    obtain ⟨hC,he⟩ := (historyCondition_iff C hs x).mp hc
    exact ⟨x,hx,he,x,hC,fun _ _ => rfl⟩
  · rintro ⟨q,hqp,he,x,hC,hx⟩
    refine ⟨x,(historyCondition_iff C hs x).mpr ⟨hC, ?_⟩,?_⟩
    · exact matching_scope_preserves_evidence hs x q
        (fun i hi => hx i (Or.inr hi)) he
    · intro i hi
      exact (hx i (Or.inl hi)).trans (hqp i hi)

theorem history_profile_sufficient (C D : Record I) (A : Scope I)
    (hs : List (Scope I × World I))
    (h : ∀ q, feasible C (unionScope A (historyScope (hs.map Prod.fst))) q ↔
      feasible D (unionScope A (historyScope (hs.map Prod.fst))) q) (p : World I) :
    feasible (historyCondition C hs) A p ↔ feasible (historyCondition D hs) A p := by
  rw [history_query_projection, history_query_projection]
  constructor
  · rintro ⟨q,ha,he,hq⟩
    exact ⟨q,ha,he,(h q).mp hq⟩
  · rintro ⟨q,ha,he,hq⟩
    exact ⟨q,ha,he,(h q).mpr hq⟩


theorem diagonal_history_recovers_projection (C : Record I) (A : Scope I)
    (Bs : List (Scope I)) (q : World I) :
    feasible C (unionScope A (historyScope Bs)) q ↔
      feasible (historyCondition C (Bs.map fun B => (B,q))) A q := by
  constructor
  · rintro ⟨x,hC,hx⟩
    refine ⟨x, (historyCondition_iff C _ x).mpr ⟨hC,?_⟩,?_⟩
    · intro e he i hi
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp he
      exact hx i (Or.inr ((historyScope_mem Bs i).mpr ⟨B,hB,hi⟩))
    · exact fun i hi => hx i (Or.inl hi)
  · rintro ⟨x,hC,hx⟩
    obtain ⟨hC,he⟩ := (historyCondition_iff C _ x).mp hC
    refine ⟨x,hC,?_⟩
    intro i hi
    rcases hi with hi | hi
    · exact hx i hi
    · obtain ⟨B,hB,hi⟩ := (historyScope_mem Bs i).mp hi
      exact he (B,q) (List.mem_map.mpr ⟨B,hB,rfl⟩) i hi

theorem history_profile_exact (C D : Record I) (A : Scope I)
    (Bs : List (Scope I)) :
    (∀ q, feasible C (unionScope A (historyScope Bs)) q ↔
      feasible D (unionScope A (historyScope Bs)) q) ↔
    (∀ (hs : List (Scope I × World I)), hs.map Prod.fst = Bs →
      ∀ p, feasible (historyCondition C hs) A p ↔ feasible (historyCondition D hs) A p) := by
  constructor
  · intro h hs hscope p
    apply history_profile_sufficient
    simpa [hscope] using h
  · intro h q
    have hscope : (Bs.map fun B => (B,q)).map Prod.fst = Bs := by
      simp [List.map_map, Function.comp_def]
    exact (diagonal_history_recovers_projection C A Bs q).trans
      ((h _ hscope q).trans (diagonal_history_recovers_projection D A Bs q).symm)

#print axioms diagonal_history_recovers_projection
#print axioms history_profile_exact
#print axioms historyCondition_iff
#print axioms historyScope_mem
#print axioms matching_scope_preserves_evidence
#print axioms history_query_projection
#print axioms history_profile_sufficient
end UCFH.ProjectionHistory
