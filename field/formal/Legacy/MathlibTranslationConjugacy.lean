import MathlibTranslationMinimum

namespace UCFH.TranslationConjugacy

open UCFH.ZModPeriod UCFH.TranslationMinimum

variable {p : ℕ} [NeZero p]
variable {V H C : Type*} [AddCommGroup V] [Module (ZMod p) V]

noncomputable def representativeCode (f : V → H) (code : V → C) (s : State f) : C :=
  code (representative f s).val

theorem representativeCode_bijective (f : V → H) [Fintype (State f)] [Fintype C]
    (code : V → C) (step : V → C → C) (readC : C → H)
    (hs : ∀ x v, step v (code x) = code (x + v))
    (hr : ∀ x, readC (code x) = f x)
    (hcard : Fintype.card (State f) = Fintype.card C) :
    Function.Bijective (representativeCode f code) := by
  have hi : Function.Injective (representativeCode f code) :=
    representative_codes_injective f code step readC hs hr
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, hcard⟩

theorem representativeCode_respects (f : V → H)
    (code : V → C) (step : V → C → C) (readC : C → H)
    (hs : ∀ x v, step v (code x) = code (x + v))
    (hr : ∀ x, readC (code x) = f x)
    (hS : Function.Surjective (representativeCode f code))
    (x : V) : representativeCode f code (enc f x) = code x := by
  rcases hS (code x) with ⟨s, he⟩
  have hraw : code (representative f s).val = code x := he
  have Hxy := exact_codes_collide f code step readC hs hr hraw
  have hxy : enc f (representative f s).val = enc f x := Quotient.sound Hxy
  have hsx : s = enc f x := (representative f s).property.symm.trans hxy
  rwa [← hsx]

theorem encoding_intertwines (f : V → H)
    (code : V → C) (step : V → C → C) (readC : C → H)
    (hs : ∀ x v, step v (code x) = code (x + v))
    (hr : ∀ x, readC (code x) = f x)
    (a : State f → C) (ha : ∀ x, a (enc f x) = code x) :
    (∀ v s, a (update f v s) = step v (a s)) ∧
    (∀ s, readC (a s) = read f s) := by
  constructor
  · intro v s
    refine Quotient.inductionOn s ?_
    intro x
    change a (update f v (enc f x)) = step v (a (enc f x))
    rw [update_enc, ha, ha, hs]
  · intro s
    refine Quotient.inductionOn s ?_
    intro x
    change readC (a (enc f x)) = read f (enc f x)
    rw [read_enc, ha, hr]

theorem encoding_map_unique (f : V → H) (code : V → C) (a b : State f → C)
    (ha : ∀ x, a (enc f x) = code x) (hb : ∀ x, b (enc f x) = code x) : a = b := by
  funext s
  refine Quotient.inductionOn s ?_
  intro x
  exact (ha x).trans (hb x).symm

theorem minimal_realization_conjugacy (f : V → H) [Fintype (State f)] [Fintype C]
    (code : V → C) (step : V → C → C) (readC : C → H)
    (hs : ∀ x v, step v (code x) = code (x + v))
    (hr : ∀ x, readC (code x) = f x)
    (hcard : Fintype.card (State f) = Fintype.card C) :
    ∃! e : State f ≃ C,
      (∀ x, e (enc f x) = code x) ∧
      (∀ v s, e (update f v s) = step v (e s)) ∧
      (∀ s, readC (e s) = read f s) := by
  classical
  have hb := representativeCode_bijective f code step readC hs hr hcard
  let e := Equiv.ofBijective (representativeCode f code) hb
  have he (x : V) : e (enc f x) = code x :=
    representativeCode_respects f code step readC hs hr hb.2 x
  exact ⟨e, ⟨he, encoding_intertwines f code step readC hs hr e he⟩,
    fun e' he' => Equiv.ext (congrFun (encoding_map_unique f code e' e he'.1 he))⟩

#print axioms representativeCode_bijective
#print axioms representativeCode_respects
#print axioms encoding_intertwines
#print axioms encoding_map_unique
#print axioms minimal_realization_conjugacy

end UCFH.TranslationConjugacy
