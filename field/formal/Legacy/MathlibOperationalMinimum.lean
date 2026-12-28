import Operational
import Mathlib.Data.Fintype.Card

namespace UCFH.OperationalMinimum

open UCFH.Operational

variable {S A Q O T : Type*}

theorem qEncode_surjective (M : Machine S A Q O) : Function.Surjective (qEncode M) := by
  intro s
  exact Quotient.inductionOn s (fun x => ⟨x, rfl⟩)

noncomputable def quotientFintype (M : Machine S A Q O) [Fintype S] :
    Fintype (QState M) := by
  classical
  exact Fintype.ofSurjective (qEncode M) (qEncode_surjective M)

theorem qEncode_eq_iff (M : Machine S A Q O) (x y : S) :
    qEncode M x = qEncode M y ↔ BehEq M x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

noncomputable def representative (M : Machine S A Q O) (s : QState M) : S :=
  Classical.choose (qEncode_surjective M s)

theorem representative_spec (M : Machine S A Q O) (s : QState M) :
    qEncode M (representative M s) = s :=
  Classical.choose_spec (qEncode_surjective M s)

theorem rep_codes_injective {M : Machine S A Q O} {N : Machine T A Q O}
    {encode : S → T} (h : Refines M N encode) :
    Function.Injective (fun s : QState M => encode (representative M s)) := by
  intro s t he
  have hx : BehEq M (representative M s) (representative M t) := summary_collisions h he
  exact (representative_spec M s).symm.trans
    (((qEncode_eq_iff M _ _).mpr hx).trans (representative_spec M t))

theorem realization_card_lower {M : Machine S A Q O} {N : Machine T A Q O}
    {encode : S → T} [Fintype (QState M)] [Fintype T] (h : Refines M N encode) :
    Fintype.card (QState M) ≤ Fintype.card T :=
  Fintype.card_le_of_injective _ (rep_codes_injective h)

theorem quotient_attains (M : Machine S A Q O) [Fintype S] :
    ∃ (fint : Fintype (QState M)),
      Refines M (quotientMachine M) (qEncode M) :=
  ⟨quotientFintype M, quotient_refines M⟩

theorem commuting_from_encoder {M : Machine S A Q O} {N : Machine T A Q O}
    {encode : S → T} (h : Refines M N encode)
    (m : QState M → T) (hm : ∀ x, m (qEncode M x) = encode x) :
    (∀ a s, m (qStep M a s) = N.step a (m s)) ∧
    (∀ q s, N.read q (m s) = qRead M q s) := by
  constructor
  · intro a s
    rcases qEncode_surjective M s with ⟨x, rfl⟩
    change m (qEncode M (M.step a x)) = N.step a (m (qEncode M x))
    rw [hm, hm, h.step_ok]
  · intro q s
    rcases qEncode_surjective M s with ⟨x, rfl⟩
    change N.read q (m (qEncode M x)) = M.read q x
    rw [hm, h.read_ok]

theorem minimal_exact_conjugacy {M : Machine S A Q O} {N : Machine T A Q O}
    {encode : S → T} [Fintype (QState M)] [Fintype T] (h : Refines M N encode)
    (hcard : Fintype.card (QState M) = Fintype.card T) :
    ∃! e : QState M ≃ T,
      (∀ x, e (qEncode M x) = encode x) ∧
      (∀ a s, e (qStep M a s) = N.step a (e s)) ∧
      (∀ q s, N.read q (e s) = qRead M q s) := by
  classical
  let g : QState M → T := fun s => encode (representative M s)
  have hb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨rep_codes_injective h, hcard⟩
  let e := Equiv.ofBijective g hb
  have he (x : S) : e (qEncode M x) = encode x := by
    rcases hb.2 (encode x) with ⟨s, hs⟩
    have hh : encode (representative M s) = encode x := hs
    have hy : qEncode M (representative M s) = qEncode M x :=
      (qEncode_eq_iff M _ _).mpr (summary_collisions h hh)
    have hsq : s = qEncode M x := (representative_spec M s).symm.trans hy
    change g (qEncode M x) = encode x
    rw [← hsq]
    exact hs
  refine ⟨e, ⟨he, commuting_from_encoder h e he⟩, ?_⟩
  intro other ho
  apply Equiv.ext
  intro s
  rcases qEncode_surjective M s with ⟨x, rfl⟩
  exact (ho.1 x).trans (he x).symm

#print axioms qEncode_eq_iff
#print axioms realization_card_lower
#print axioms quotient_attains
#print axioms minimal_exact_conjugacy

end UCFH.OperationalMinimum
