import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/- C72B-T2: arbitrary actually available sender/receiver views and target,
   including the target-only sender as a specialization. -/
namespace GSD.B04.Access

def Works {X S T Q M : Type} (side : X → S) (seen : X → T) (goal : X → Q)
    (e : T → M) : Prop :=
  ∃ d : S → M → Q, ∀ x, d (side x) (e (seen x)) = goal x

-- Loops are possible when a third available view fails to determine the goal even jointly.
def Conflict {X S T Q : Type} (side : X → S) (seen : X → T) (goal : X → Q)
    (a b : T) : Prop :=
  ∃ x y, seen x = a ∧ seen y = b ∧ side x = side y ∧ goal x ≠ goal y

theorem encoder_iff_separates {X S T Q M : Type} [Nonempty Q]
    (s : X → S) (t : X → T) (q : X → Q) (e : T → M) :
    Works s t q e ↔ ∀ a b, Conflict s t q a b → e a ≠ e b := by
  classical
  constructor
  · rintro ⟨d,ok⟩ a b ⟨x,y,hx,hy,hs,hg⟩ he
    apply hg
    rw [← ok x, ← ok y, hs, hx, hy, he]
  · intro proper
    let d (i : S) (m : M) : Q :=
      if h : ∃ x, s x = i ∧ e (t x) = m then q (Classical.choose h)
      else Classical.choice (inferInstance : Nonempty Q)
    refine ⟨d,?_⟩
    intro x
    have h : ∃ y, s y = s x ∧ e (t y) = e (t x) := ⟨x,rfl,rfl⟩
    dsimp only [d]
    rw [dif_pos h]
    by_contra hne
    have hw := Classical.choose_spec h
    exact proper _ _ ⟨_,x,rfl,rfl,hw.1,hne⟩ hw.2

theorem unrestricted_messages_iff_jointly_determines {X S T Q : Type} [Nonempty Q]
    (s : X → S) (t : X → T) (q : X → Q) :
    Works s t q id ↔ ∀ x y, s x = s y → t x = t y → q x = q y := by
  classical
  constructor
  · rintro ⟨d,h⟩ x y hs ht
    rw [← h x,← h y,hs,ht]
  · intro h
    apply (encoder_iff_separates _ _ _ _).mpr
    rintro a b ⟨x,y,hx,hy,hs,hq⟩ hab
    exact hq (h x y hs (hx.trans (hab.trans hy.symm)))

theorem target_only_complete_graph_lower {X S Q M : Type} [Nonempty Q] [Fintype Q]
    [Fintype M] (s : X → S) (q : X → Q) (e : Q → M)
    (pairCoverage : ∀ a b, a ≠ b → Conflict s q q a b)
    (exactCode : Works s q q e) : Fintype.card Q ≤ Fintype.card M := by
  classical
  apply Fintype.card_le_of_injective e
  intro a b he
  by_contra hn
  exact (encoder_iff_separates _ _ _ _).mp exactCode a b (pairCoverage a b hn) he

theorem send_target_achieves {X S Q : Type} (s : X → S) (q : X → Q) :
    Works s q q id := ⟨fun _ y => y, fun _ => rfl⟩

-- Unordered two-point receiver sets: the target can be either point.
abbrev PairSide (Q : Type) := {s : Finset Q // s.card = 2}
abbrev PairWorld (Q : Type) := (s : PairSide Q) × {v : Q // v ∈ s.val}
def pairSide {Q : Type} (w : PairWorld Q) : PairSide Q := w.1
def pairTarget {Q : Type} (w : PairWorld Q) : Q := w.2.val

theorem pair_target_only_needs_all {Q M : Type} [Fintype Q] [Fintype M] [Nonempty Q]
    (e : Q → M) (ok : Works (@pairSide Q) pairTarget pairTarget e) :
    Fintype.card Q ≤ Fintype.card M := by
  classical
  apply target_only_complete_graph_lower pairSide pairTarget e _ ok
  intro a b hab
  let s : PairSide Q := ⟨{a,b},by simp [hab]⟩
  let x : PairWorld Q := ⟨s, a, by simp [s]⟩
  let y : PairWorld Q := ⟨s, b, by simp [s]⟩
  exact ⟨x,y,rfl,rfl,rfl,hab⟩

theorem pair_full_sender_two_suffice {Q : Type} :
    ∃ e : PairWorld Q → Fin 2, Works pairSide id pairTarget e := by
  classical
  have hcard (s : PairSide Q) : Fintype.card {v : Q // v ∈ s.val} = 2 := by
    simpa using s.property
  let loc (s : PairSide Q) := Fintype.equivFinOfCardEq (hcard s)
  exact ⟨fun w => loc w.1 w.2, fun s m => ((loc s).symm m).val, fun w => by
    dsimp only [id_eq,pairSide,pairTarget]
    rw [Equiv.symm_apply_apply]⟩

theorem pair_full_sender_at_least_two {Q M : Type} [Fintype M] (s : PairSide Q)
    (e : PairWorld Q → M) (ok : Works pairSide id pairTarget e) : 2 ≤ Fintype.card M := by
  classical
  rcases ok with ⟨d,h⟩
  have inj : Function.Injective (fun v : {v : Q // v ∈ s.val} => e ⟨s,v⟩) := by
    intro a b hab
    exact Subtype.ext (((h ⟨s,a⟩).symm).trans ((congrArg (d s) hab).trans (h ⟨s,b⟩)))
  have lower := Fintype.card_le_of_injective _ inj
  simpa [s.property] using lower

#print axioms pair_target_only_needs_all
#print axioms pair_full_sender_two_suffice
#print axioms pair_full_sender_at_least_two
#print axioms encoder_iff_separates
#print axioms unrestricted_messages_iff_jointly_determines
#print axioms target_only_complete_graph_lower
#print axioms send_target_achieves
end GSD.B04.Access
