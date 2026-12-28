import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/- C81R-T1: the finite, deterministic, side-aware alphabet contract.
   The sender sees the actual state, including its two view labels.
   The finite fiber is the set of distinct targets, not the set of raw states. -/
namespace GSD.B04.SideAware

def Code {X P Q : Type} (p : X → P) (q : X → Q) (M : Type) : Prop :=
  ∃ (enc : X → M) (dec : P → M → Q), ∀ x, dec (p x) (enc x) = q x

def Targets {X P Q : Type} (p : X → P) (q : X → Q) (i : P) :=
  { v : Q // ∃ x, p x = i ∧ q x = v }

theorem code_iff_local_embedding {X P Q M : Type} [Nonempty Q]
    (p : X → P) (q : X → Q) :
    Code p q M ↔ ∀ i, Nonempty (Targets p q i ↪ M) := by
  classical
  constructor
  · rintro ⟨enc,dec,ok⟩ i
    let rep (v : Targets p q i) : X := Classical.choose v.property
    have h (v : Targets p q i) : p (rep v) = i ∧ q (rep v) = v.val :=
      Classical.choose_spec v.property
    have decode (v : Targets p q i) : dec i (enc (rep v)) = v.val := by
      exact (congrArg (fun j => dec j (enc (rep v))) (h v).1.symm).trans ((ok (rep v)).trans (h v).2)
    refine ⟨⟨fun v => enc (rep v), ?_⟩⟩
    intro a b hab
    exact Subtype.ext ((decode a).symm.trans ((congrArg (dec i) hab).trans (decode b)))
  · intro all
    let e (i : P) := Classical.choice (all i)
    let observed (x : X) : Targets p q (p x) := ⟨q x,x,rfl,rfl⟩
    let dec (i : P) (m : M) : Q :=
      if h : ∃ v : Targets p q i, e i v = m then (Classical.choose h).val
      else Classical.choice (inferInstance : Nonempty Q)
    refine ⟨fun x => e (p x) (observed x), dec, ?_⟩
    intro x
    have h : ∃ v : Targets p q (p x), e (p x) v = e (p x) (observed x) := ⟨_,rfl⟩
    dsimp only [dec]
    rw [dif_pos h]
    exact congrArg Subtype.val ((e (p x)).injective (Classical.choose_spec h))

noncomputable instance targetFintype {X P Q : Type} [Fintype Q] (p : X → P)
    (q : X → Q) (i : P) : Fintype (Targets p q i) := by
  classical
  unfold Targets
  infer_instance

theorem finite_alphabet_iff {X P Q : Type} [Nonempty Q] [Fintype Q]
    (p : X → P) (q : X → Q) (k : Nat) :
    Code p q (Fin k) ↔ ∀ i, Fintype.card (Targets p q i) ≤ k := by
  rw [code_iff_local_embedding]
  simp only [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]

theorem compose {X P Q R M N : Type} {p : X → P} {q : X → Q} {r : X → R}
    (h : Code p q M) (g : Code q r N) : Code p r (M × N) := by
  rcases h with ⟨e,d,u⟩
  rcases g with ⟨f,b,v⟩
  exact ⟨fun x => (e x,f x), fun i m => b (d i m.1) m.2, fun x => by simp [u,v]⟩

theorem multiplicative_triangle {X P Q R : Type} [Nonempty R] [Fintype R]
    {p : X → P} {q : X → Q} {r : X → R} {m n : Nat}
    (h : Code p q (Fin m)) (g : Code q r (Fin n)) (i : P) :
    Fintype.card (Targets p r i) ≤ m*n := by
  obtain ⟨emb⟩ := (code_iff_local_embedding p r).mp (compose h g) i
  simpa using Fintype.card_le_of_embedding emb

theorem joint_refinement_same_budget {X P Q M : Type} {p : X → P} {q : X → Q} :
    Code p (fun x => (p x,q x)) M ↔ Code p q M := by
  constructor
  · rintro ⟨e,d,h⟩
    exact ⟨e, fun i m => (d i m).2, fun x => congrArg Prod.snd (h x)⟩
  · rintro ⟨e,d,h⟩
    exact ⟨e, fun i m => (i,d i m), fun x => by simp [h]⟩

-- A singleton alphabet conveys no additional distinction. Unobserved receiver
-- labels may decode arbitrarily; nonempty Q supplies a default there.
theorem singleton_iff_refines {X P Q : Type} [Nonempty Q] (p : X → P) (q : X → Q) :
    Code p q Unit ↔ ∀ x y, p x = p y → q x = q y := by
  classical
  constructor
  · rintro ⟨e,d,h⟩ x y hs
    rw [← h x, ← h y, hs, Subsingleton.elim (e x) (e y)]
  · intro h
    apply (code_iff_local_embedding _ _).mpr
    intro i
    refine ⟨⟨fun _ => (),?_⟩⟩
    intro a b _
    rcases a with ⟨a,x,hx,rfl⟩
    rcases b with ⟨b,y,hy,rfl⟩
    exact Subtype.ext (h x y (hx.trans hy.symm))

#print axioms singleton_iff_refines
#print axioms code_iff_local_embedding
#print axioms finite_alphabet_iff
#print axioms compose
#print axioms multiplicative_triangle
#print axioms joint_refinement_same_budget
end GSD.B04.SideAware
