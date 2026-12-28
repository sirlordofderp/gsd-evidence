import MathlibApproximateMigration
import Mathlib.Data.List.Dedup

namespace UCFH.EvidenceTree

variable {X Q T Old : Type*}

inductive Tree (Q : Type*)
  | leaf
  | ask (q : Q) (no yes : Tree Q)

def transcript (evidence : Q → X → Bool) (x : X) : Tree Q → List Bool
  | .leaf => []
  | .ask q no yes =>
    evidence q x :: (if evidence q x then transcript evidence x yes else transcript evidence x no)

def queries (evidence : Q → X → Bool) (x : X) : Tree Q → List Q
  | .leaf => []
  | .ask q no yes =>
    q :: (if evidence q x then queries evidence x yes else queries evidence x no)

theorem transcript_eq_of_path_agreement (evidence : Q → X → Bool) (x y : X) (tree : Tree Q)
    (h : ∀ q ∈ queries evidence x tree, evidence q x = evidence q y) :
    transcript evidence x tree = transcript evidence y tree := by
  induction tree with
  | leaf => rfl
  | ask q no yes ihno ihyes =>
    have hq : evidence q x = evidence q y := h q (by simp [queries])
    cases hx : evidence q x with
    | false =>
      have hy : evidence q y = false := hq.symm.trans hx
      have hr : ∀ j ∈ queries evidence x no, evidence j x = evidence j y := by
        intro j hj
        exact h j (by simp [queries,hx,hj])
      simp [transcript,hx,hy,ihno hr]
    | true =>
      have hy : evidence q y = true := hq.symm.trans hx
      have hr : ∀ j ∈ queries evidence x yes, evidence j x = evidence j y := by
        intro j hj
        exact h j (by simp [queries,hx,hj])
      simp [transcript,hx,hy,ihyes hr]

theorem exact_tree_iff_leaf_consistency (evidence : Q → X → Bool) (target : X → T)
    (cell : Set X) (tree : Tree Q) (fallback : T) :
    (∃ decode : List Bool → T, ∀ x ∈ cell, decode (transcript evidence x tree) = target x) ↔
      ∀ x ∈ cell, ∀ y ∈ cell, transcript evidence x tree = transcript evidence y tree →
        target x = target y := by
  constructor
  · rintro ⟨dec,hd⟩ x hx y hy he
    rw [← hd x hx, ← hd y hy, he]
  · intro h
    classical
    let decode : List Bool → T := fun leaf =>
      if hl : ∃ x : X, x ∈ cell ∧ transcript evidence x tree = leaf then
        target (Classical.choose hl) else fallback
    refine ⟨decode, ?_⟩
    intro x hx
    have he : ∃ y : X, y ∈ cell ∧ transcript evidence y tree = transcript evidence x tree :=
      ⟨x,hx,rfl⟩
    change (if hl : ∃ y : X, y ∈ cell ∧ transcript evidence y tree = transcript evidence x tree
      then target (Classical.choose hl) else fallback) = target x
    rw [dif_pos he]
    exact h (Classical.choose he) (Classical.choose_spec he).1 x hx (Classical.choose_spec he).2

theorem evidence_indistinguishable_obstruction (evidence : Q → X → Bool) (target : X → T)
    (cell : Set X) {x y : X} (hx : x ∈ cell) (hy : y ∈ cell)
    (he : ∀ q, evidence q x = evidence q y) (hnt : target x ≠ target y) (tree : Tree Q) :
    ¬ ∃ decode : List Bool → T, ∀ z ∈ cell, decode (transcript evidence z tree) = target z := by
  rintro ⟨dec,hd⟩
  apply hnt
  rw [← hd x hx, ← hd y hy]
  exact congrArg dec (transcript_eq_of_path_agreement evidence x y tree (fun q _ => he q))

def bitRead (n : Nat) (i : Fin n) (x : Fin n → Bool) : Bool := x i
def allFalse (n : Nat) : Fin n → Bool := fun _ => false
def singleTrue (n : Nat) (i : Fin n) : Fin n → Bool := fun j => decide (j = i)

noncomputable def orTarget (n : Nat) (x : Fin n → Bool) : Bool := by
  classical
  exact decide (∃ i, x i = true)

theorem or_zero_path_reads_all (n : Nat) (tree : Tree (Fin n)) (decode : List Bool → Bool)
    (h : ∀ x, decode (transcript (bitRead n) x tree) = orTarget n x) (i : Fin n) :
    i ∈ queries (bitRead n) (allFalse n) tree := by
  by_contra hi
  have he := transcript_eq_of_path_agreement (bitRead n) (allFalse n) (singleTrue n i) tree
    (by
      intro j hj
      have hne : j ≠ i := by intro hj'; subst j; exact hi hj
      simp [bitRead,allFalse,singleTrue,hne])
  have heq : orTarget n (allFalse n) = orTarget n (singleTrue n i) := by
    rw [← h, ← h, he]
  have hfalse : orTarget n (allFalse n) = false := by simp [orTarget,allFalse]
  have htrue : orTarget n (singleTrue n i) = true := by
    unfold orTarget
    apply decide_eq_true
    exact ⟨i, by simp [singleTrue]⟩
  rw [hfalse,htrue] at heq
  contradiction

theorem or_query_count_lower (n : Nat) (tree : Tree (Fin n)) (decode : List Bool → Bool)
    (h : ∀ x, decode (transcript (bitRead n) x tree) = orTarget n x) :
    n ≤ (queries (bitRead n) (allFalse n) tree).length := by
  let path := queries (bitRead n) (allFalse n) tree
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ path.toFinset := by
    intro i _
    exact List.mem_toFinset.mpr (or_zero_path_reads_all n tree decode h i)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ,Fintype.card_fin] at hc
  exact hc.trans (List.toFinset_card_le path)

#print axioms transcript_eq_of_path_agreement
#print axioms exact_tree_iff_leaf_consistency
#print axioms evidence_indistinguishable_obstruction
#print axioms or_zero_path_reads_all
#print axioms or_query_count_lower

end UCFH.EvidenceTree
