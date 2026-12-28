import Mathlib.Tactic
namespace CSC08.CoverProbe
variable {A I : Type*}
def Hit (s w : Set A) : Prop := ∃ a, a ∈ s ∧ a ∈ w
def Agrees (probe : I → Set A) (w v : Set A) : Prop :=
  ∀ i, Hit (probe i) w ↔ Hit (probe i) v
def Covers (probe : I → Set A) (t : Set A) : Prop :=
  ∀ a ∈ t, ∃ i, a ∈ probe i ∧ probe i ⊆ t
def Determines (probe : I → Set A) (t : Set A) : Prop :=
  ∀ w v : Set A, Agrees probe w v → (Hit t w ↔ Hit t v)

theorem flip_transcript {probe : I → Set A} {t : Set A} {a : A}
    (blind : ∀ i, a ∈ probe i → ¬ probe i ⊆ t) :
    Agrees probe tᶜ (insert a tᶜ) := by
  classical
  intro i
  constructor
  · rintro ⟨b,hb,hw⟩; exact ⟨b,hb,Set.mem_insert_of_mem _ hw⟩
  · rintro ⟨b,hb,hw⟩
    rcases Set.mem_insert_iff.mp hw with eq | prior
    · subst b
      have hn := blind i hb
      have he : ∃ c ∈ probe i, c ∉ t := by
        by_contra! neg
        exact hn (fun x hx => neg x hx)
      exact he
    · exact ⟨b,hb,prior⟩

theorem cover_suffices {probe : I → Set A} {t : Set A} (c : Covers probe t) :
    Determines probe t := by
  have transfer : ∀ w v : Set A, Agrees probe w v → Hit t w → Hit t v := by
    intro w v ag h
    obtain ⟨a,ht,hw⟩ := h
    obtain ⟨i,ha,sub⟩ := c a ht
    obtain ⟨b,hb,hv⟩ := (ag i).mp ⟨a,ha,hw⟩
    exact ⟨b,sub hb,hv⟩
  intro w v ag
  exact ⟨transfer w v ag, transfer v w (fun i => (ag i).symm)⟩

theorem determines_iff_cover (probe : I → Set A) (t : Set A) :
    Determines probe t ↔ Covers probe t := by
  classical
  refine ⟨?_,cover_suffices⟩
  intro det a ha
  by_contra! blind
  have ag := flip_transcript (t := t) (a := a) blind
  obtain ⟨b,hb,hn⟩ := (det tᶜ (insert a tᶜ) ag).mpr
    ⟨a,ha,Set.mem_insert _ _⟩
  exact hn hb

theorem full_map_needs_singletons (probe : I → Set A) :
    (∀ a : A, Determines probe {a}) ↔ (∀ a : A, ∃ i, probe i = {a}) := by
  constructor
  · intro h a
    obtain ⟨i,hi,hs⟩ := ((determines_iff_cover probe {a}).mp (h a)) a (by simp)
    exact ⟨i,Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr hi)⟩
  · intro h a
    apply (determines_iff_cover probe {a}).mpr
    intro b hb; obtain ⟨i,eq⟩ := h a
    exact ⟨i,eq ▸ hb,eq ▸ Set.Subset.rfl⟩
-- A finite adaptive policy, one observation bit per node.
inductive Policy (ι : Type*) where
  | done (answer : Bool)
  | ask (key : ι) (lo hi : Policy ι)

def exec (reply : I → Bool) : Policy I → Bool × List I
  | .done b => (b, [])
  | .ask i l r =>
    let p := if reply i then exec reply r else exec reply l
    (p.1, i :: p.2)

theorem replay_agreement (u v : I → Bool) (p : Policy I)
    (h : ∀ i ∈ (exec u p).2, u i = v i) : exec v p = exec u p := by
  induction p with
  | done b => rfl
  | ask i l r left right =>
    cases hi : u i with
    | false =>
      have hv : v i = false := (h i (by simp [exec,hi])).symm.trans hi
      have rest := left (fun j hj => h j (by simp [exec,hi,hj]))
      simp [exec,hi,hv,rest]
    | true =>
      have hv : v i = true := (h i (by simp [exec,hi])).symm.trans hi
      have rest := right (fun j hj => h j (by simp [exec,hi,hj]))
      simp [exec,hi,hv,rest]

-- Even an adaptive correct classifier must buy a within-target cover on
-- the single shared baseline world. This works without assuming fixed depth.
noncomputable def bits (probe : I → Set A) (w : Set A) (i : I) : Bool := by
  classical exact decide (Hit (probe i) w)

theorem adaptive_baseline_cover (probe : I → Set A) (t : Set A) (p : Policy I)
    (correct : ∀ w, (exec (bits probe w) p).1 = true ↔ Hit t w) :
    ∀ a ∈ t, ∃ i ∈ (exec (bits probe tᶜ) p).2, a ∈ probe i ∧ probe i ⊆ t := by
  classical
  intro a ha
  by_contra! blind
  let L := (exec (bits probe tᶜ) p).2
  let q : {i // i ∈ L} → Set A := fun j => probe j.val
  have ag : Agrees q tᶜ (insert a tᶜ) :=
    flip_transcript (fun j => blind j.val j.property)
  have same := replay_agreement (bits probe tᶜ) (bits probe (insert a tᶜ)) p (by
    intro i hi
    have ih : Hit (probe i) tᶜ ↔ Hit (probe i) (insert a tᶜ) := ag ⟨i, hi⟩
    simp only [bits, propext ih])
  have yes := (correct (insert a tᶜ)).mpr ⟨a,ha,Set.mem_insert _ _⟩
  rw [same] at yes
  obtain ⟨b, hb, hn⟩ := (correct tᶜ).mp yes
  exact hn hb

end CSC08.CoverProbe
