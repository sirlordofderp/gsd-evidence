import ProjectionHistory
import MathlibProfileFloor
open UCFH.ProjectionProfile UCFH.ProjectionHistory

namespace UCFH.HistoryFloor
universe u v w x
variable {I : Type u} {Q : Type v} {R : Type w} {Code : Type x}

def scopeProfile (record : R → Record I) (query : Q → Scope I)
    (obs : Q → List (Scope I)) (r : R) : Q → World I → Prop :=
  fun t q => feasible (record r) (unionScope (query t) (historyScope (obs t))) q

def Profile (record : R → Record I) (query : Q → Scope I)
    (obs : Q → List (Scope I)) :=
  Set.range (scopeProfile record query obs)

def encodeProfile (record : R → Record I) (query : Q → Scope I)
    (obs : Q → List (Scope I)) (r : R) : Profile record query obs :=
  ⟨scopeProfile record query obs r, ⟨r,rfl⟩⟩

def ValidHistory (obs : Q → List (Scope I)) (t : Q) :=
  { hs : List (Scope I × World I) // hs.map Prod.fst = obs t }

def actualAnswer (record : R → Record I) (query : Q → Scope I)
    (obs : Q → List (Scope I)) (r : R) (t : Q) (hs : ValidHistory obs t)
    (p : World I) : Prop :=
  feasible (historyCondition (record r) hs.val) (query t) p

def profileAnswer (record : R → Record I) (query : Q → Scope I)
    (obs : Q → List (Scope I)) (P : Profile record query obs)
    (t : Q) (hs : ValidHistory obs t) (p : World I) : Prop :=
  ∃ q, agreesOn (query t) q p ∧ evidenceAgrees hs.val q ∧ P.val t q

theorem profileAnswer_exact (record : R → Record I) (query : Q → Scope I)
    (obs : Q → List (Scope I)) (r : R) (t : Q) (hs : ValidHistory obs t)
    (p : World I) :
    profileAnswer record query obs (encodeProfile record query obs r) t hs p ↔
      actualAnswer record query obs r t hs p := by
  unfold profileAnswer actualAnswer encodeProfile scopeProfile
  rw [history_query_projection, hs.property]

theorem exact_profile_iff_history_answers (record : R → Record I)
    (query : Q → Scope I) (obs : Q → List (Scope I)) (r r' : R) :
    encodeProfile record query obs r = encodeProfile record query obs r' ↔
      ∀ t (hs : ValidHistory obs t) p,
        actualAnswer record query obs r t hs p ↔ actualAnswer record query obs r' t hs p := by
  constructor
  · intro hp t hs p
    have h := profileAnswer_exact record query obs r t hs p
    rw [hp] at h
    exact h.symm.trans (profileAnswer_exact record query obs r' t hs p)
  · intro h
    apply Subtype.ext
    funext t q
    apply propext
    exact (history_profile_exact (record r) (record r') (query t) (obs t)).mpr
      (fun hs he p => h t ⟨hs,he⟩ p) q

theorem exact_history_card_lower (record : R → Record I) (query : Q → Scope I)
    (obs : Q → List (Scope I)) [Fintype (Profile record query obs)] [Fintype Code]
    (encode : R → Code) (decode : Code → (t : Q) → ValidHistory obs t → World I → Prop)
    (h : ∀ r t hs p, decode (encode r) t hs p ↔ actualAnswer record query obs r t hs p) :
    Fintype.card (Profile record query obs) ≤ Fintype.card Code := by
  classical
  have onto : Function.Surjective (encodeProfile record query obs) := by
    intro p
    obtain ⟨r,hr⟩ := p.property
    exact ⟨r,Subtype.ext hr⟩
  let rep : Profile record query obs → R := fun p => Classical.choose (onto p)
  have hrep : ∀ p, encodeProfile record query obs (rep p) = p :=
    fun p => Classical.choose_spec (onto p)
  apply Fintype.card_le_of_injective (fun p => encode (rep p))
  intro a b hab
  change encode (rep a) = encode (rep b) at hab
  have he : encodeProfile record query obs (rep a) =
      encodeProfile record query obs (rep b) := by
    apply (exact_profile_iff_history_answers record query obs _ _).mpr
    intro t hs p
    exact (h (rep a) t hs p).symm.trans
      ((by rw [hab]) : decode (encode (rep a)) t hs p ↔
        decode (encode (rep b)) t hs p) |>.trans (h (rep b) t hs p)
  exact (hrep a).symm.trans (he.trans (hrep b))


theorem exact_history_bit_lower (record : R → Record I) (query : Q → Scope I)
    (obs : Q → List (Scope I)) [Fintype (Profile record query obs)] (bits : ℕ)
    (encode : R → (Fin bits → Bool))
    (decode : (Fin bits → Bool) → (t : Q) → ValidHistory obs t → World I → Prop)
    (h : ∀ r t hs p, decode (encode r) t hs p ↔ actualAnswer record query obs r t hs p) :
    Fintype.card (Profile record query obs) ≤ 2^bits := by
  simpa [Fintype.card_fun] using exact_history_card_lower record query obs encode decode h

#print axioms exact_history_bit_lower
#print axioms profileAnswer_exact
#print axioms exact_profile_iff_history_answers
#print axioms exact_history_card_lower
end UCFH.HistoryFloor
