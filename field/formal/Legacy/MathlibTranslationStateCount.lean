import MathlibTranslationCardinality

namespace UCFH.TranslationStateCount

open UCFH.ZModPeriod UCFH.TranslationMinimum UCFH.TranslationCardinality

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {V H : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable [FiniteDimensional (ZMod p) V]

noncomputable def stateCoordinates (f : V → H) :
    State f ≃ (Fin (FiniteDimensional.finrank (ZMod p) (AlgebraicState (p := p) f)) → ZMod p) :=
  (stateEquiv (p := p) f).trans
    (FiniteDimensional.finBasis (ZMod p) (AlgebraicState (p := p) f)).equivFun.toEquiv

noncomputable def stateFintype (f : V → H) : Fintype (State f) :=
  Fintype.ofEquiv _ (stateCoordinates (p := p) f).symm

theorem card_state_eq_pow (f : V → H) [Fintype (State f)] :
    Fintype.card (State f) = p ^ FiniteDimensional.finrank (ZMod p) (AlgebraicState (p := p) f) := by
  rw [Fintype.card_congr (stateCoordinates (p := p) f)]
  simp [Fintype.card_fun, ZMod.card]

theorem quotient_rank_eq_sub (f : V → H) :
    FiniteDimensional.finrank (ZMod p) (AlgebraicState (p := p) f) =
      FiniteDimensional.finrank (ZMod p) V -
        FiniteDimensional.finrank (ZMod p) (periodSubmodule (p := p) f) := by
  have he : FiniteDimensional.finrank (ZMod p) (AlgebraicState (p := p) f) +
      FiniteDimensional.finrank (ZMod p) (periodSubmodule (p := p) f) =
      FiniteDimensional.finrank (ZMod p) V := by
    first
    | exact Submodule.finrank_quotient_add_finrank (periodSubmodule (p := p) f)
    | exact FiniteDimensional.finrank_quotient_add_finrank (periodSubmodule (p := p) f)
  omega

theorem card_state_eq_pow_codim (f : V → H) [Fintype (State f)] :
    Fintype.card (State f) = p ^
      (FiniteDimensional.finrank (ZMod p) V -
        FiniteDimensional.finrank (ZMod p) (periodSubmodule (p := p) f)) := by
  rw [card_state_eq_pow (p := p), quotient_rank_eq_sub (p := p)]

theorem power_le_codes {C : Type*} [Fintype C] (f : V → H)
    (code : V → C) (step : V → C → C) (readC : C → H)
    (hs : ∀ x v, step v (code x) = code (x + v))
    (hr : ∀ x, readC (code x) = f x) :
    p ^ FiniteDimensional.finrank (ZMod p) (AlgebraicState (p := p) f) ≤ Fintype.card C := by
  letI := stateFintype (p := p) f
  rw [← card_state_eq_pow (p := p) f]
  exact finite_codes_lower_bound f code step readC hs hr

#print axioms stateCoordinates
#print axioms card_state_eq_pow
#print axioms quotient_rank_eq_sub
#print axioms card_state_eq_pow_codim
#print axioms power_le_codes

end UCFH.TranslationStateCount
