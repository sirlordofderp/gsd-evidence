import Mathlib.FieldTheory.Finite.Basic

namespace UCFH.ProfileFloor

universe u v w z q
variable {Record : Type u} {Profile : Type v} {Code : Type w}
variable {Task : Type z} {Answer : Type q}

def Separates (answer : Profile → Task → Answer) : Prop :=
  ∀ ⦃p p' : Profile⦄, (∀ t, answer p t = answer p' t) → p = p'

def Exact (profile : Record → Profile) (answer : Profile → Task → Answer)
    (encode : Record → Code) (decode : Code → Task → Answer) : Prop :=
  ∀ x t, decode (encode x) t = answer (profile x) t

theorem equal_codes_equal_profiles (profile : Record → Profile)
    (answer : Profile → Task → Answer) (encode : Record → Code)
    (decode : Code → Task → Answer) (sep : Separates answer)
    (h : Exact profile answer encode decode) {x y : Record} (hz : encode x = encode y) :
    profile x = profile y := by
  apply sep
  intro t
  calc
    answer (profile x) t = decode (encode x) t := (h x t).symm
    _ = decode (encode y) t := congrArg (fun c => decode c t) hz
    _ = answer (profile y) t := h y t

theorem exact_card_lower [Fintype Profile] [Fintype Code]
    (profile : Record → Profile) (onto : Function.Surjective profile)
    (answer : Profile → Task → Answer) (sep : Separates answer)
    (encode : Record → Code) (decode : Code → Task → Answer)
    (h : Exact profile answer encode decode) :
    Fintype.card Profile ≤ Fintype.card Code := by
  let rep : Profile → Record := fun p => Classical.choose (onto p)
  have hrep : ∀ p, profile (rep p) = p := fun p => Classical.choose_spec (onto p)
  apply Fintype.card_le_of_injective (fun p => encode (rep p))
  intro p p' he
  have hp := equal_codes_equal_profiles profile answer encode decode sep h he
  exact (hrep p).symm.trans (hp.trans (hrep p'))

theorem profile_encoder_exact (profile : Record → Profile)
    (answer : Profile → Task → Answer) :
    Exact profile answer profile answer := by
  intro x t
  rfl

theorem profile_floor_attained [Fintype Profile]
    (profile : Record → Profile) (answer : Profile → Task → Answer) :
    ∃ encode : Record → Profile, ∃ decode : Profile → Task → Answer,
      Exact profile answer encode decode ∧ Fintype.card Profile = Fintype.card Profile :=
  ⟨profile, answer, profile_encoder_exact profile answer, rfl⟩

-- For a profile stored literally as a vector of answers, extensionality supplies separation.
theorem answer_vectors_separate :
    Separates (fun (p : Task → Answer) t => p t) := by
  intro p p' h
  exact funext h

#print axioms equal_codes_equal_profiles
#print axioms exact_card_lower
#print axioms profile_encoder_exact
#print axioms profile_floor_attained
#print axioms answer_vectors_separate

end UCFH.ProfileFloor
