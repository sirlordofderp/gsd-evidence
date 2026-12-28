import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import GroupMarks

/-! BRG-032: diagonal orbits recover the permutation character, not the G-set. -/
namespace GSD34.DiagonalOrbits

open scoped BigOperators
open MulAction
universe u v w

variable (G : Type u) [Group G] [Fintype G]
variable (X : Type v) (R : Type w) [MulAction G X] [MulAction G R]

/-- Fixed-point counts of each named group element. -/
noncomputable def character (g : G) : Nat := Nat.card (fixedBy X g)

noncomputable def orbits : Nat := Nat.card (orbitRel.Quotient G X)

private def fixedPairEquiv (g : G) : (fixedBy (X × R) g) ≃
    (fixedBy X g) × (fixedBy R g) where
  toFun p :=
    (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
  invFun p := ⟨(p.1.1,p.2.1), Prod.ext p.1.2 p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixed_pair_count (g : G) :
    character G (X × R) g = character G X g * character G R g := by
  unfold character
  rw [Nat.card_congr (fixedPairEquiv G X R g), Nat.card_prod]

/-- Burnside with the denominator cleared, for the diagonal action. -/
theorem orbit_pairing [Finite X] [Finite R] :
    (∑ g : G, character G X g * character G R g) =
      orbits G (X × R) * Fintype.card G := by
  classical
  letI (g : G) : Fintype (fixedBy (X × R) g) := Fintype.ofFinite _
  letI : Fintype (orbitRel.Quotient G (X × R)) := Fintype.ofFinite _
  simp_rw [← fixed_pair_count G X R, character, orbits, Nat.card_eq_fintype_card]
  exact sum_card_fixedBy_eq_card_orbits_mul_card_group G (X × R)

/-- Integer division here is exact because the numerator is Burnside's sum. -/
theorem orbit_average [Finite X] [Finite R] :
    orbits G (X × R) =
      (∑ g : G, character G X g * character G R g) / Fintype.card G := by
  rw [orbit_pairing G X R]
  exact (Nat.mul_div_cancel _ Fintype.card_pos).symm

private theorem sum_sq_eq_zero {a b : G → ℤ}
    (ha : (∑ g, a g * a g) = ∑ g, b g * a g)
    (hb : (∑ g, a g * b g) = ∑ g, b g * b g) :
    ∀ g, a g = b g := by
  have hz : (∑ g : G, (a g - b g)^2) = 0 := calc
    _ = (∑ g, (a g * a g - b g * a g)) -
          (∑ g, (a g * b g - b g * b g)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _; ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ha, hb]
      simp
  have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun g (_ : g ∈ (Finset.univ : Finset G)) => sq_nonneg (a g - b g))).mp hz
  intro g
  have hg := h g (Finset.mem_univ g)
  exact sub_eq_zero.mp (pow_eq_zero hg)

/-- Only the two candidate actions are needed as comparators for this converse. -/
theorem two_comparators [Finite X] [Finite R]
    (hx : orbits G (X × X) = orbits G (R × X))
    (hr : orbits G (X × R) = orbits G (R × R)) :
    ∀ g : G, character G X g = character G R g := by
  let a g : ℤ := character G X g
  let b g : ℤ := character G R g
  have ha : (∑ g, a g * a g) = ∑ g, b g * a g := by
    have h : (∑ g, character G X g * character G X g) =
        ∑ g, character G R g * character G X g := by
      rw [orbit_pairing G X X, orbit_pairing G R X, hx]
    dsimp [a, b]
    exact_mod_cast h
  have hb : (∑ g, a g * b g) = ∑ g, b g * b g := by
    have h : (∑ g, character G X g * character G R g) =
        ∑ g, character G R g * character G R g := by
      rw [orbit_pairing G X R, orbit_pairing G R R, hr]
    dsimp [a, b]
    exact_mod_cast h
  intro g
  have hg := sum_sq_eq_zero G ha hb g
  dsimp [a, b] at hg
  exact_mod_cast hg

/-- Equality of all the named diagonal orbit counts is exactly equality
of the permutation characters. -/
theorem all_comparators_iff (Y : Type v) [MulAction G Y] [Finite X] [Finite Y] :
    (∀ (T : Type v) [MulAction G T] [Finite T],
        orbits G (X × T) = orbits G (Y × T)) ↔
      ∀ g : G, character G X g = character G Y g := by
  constructor
  · intro h
    exact two_comparators G X Y (h X) (h Y)
  · intro h T _ _
    rw [orbit_average G X T, orbit_average G Y T]
    simp_rw [h]


section Klein

open GSD8.GroupMarks

private abbrev KG := GSD8.GroupMarks.K
private abbrev LX := GSD8.GroupMarks.X
private abbrev RY := GSD8.GroupMarks.Y

local instance kleinGroup : Group KG where
  mul := addK
  one := (false,false)
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide

local instance kleinLeft : MulAction KG LX where
  smul := actX
  one_smul := action_laws.1
  mul_smul := action_laws.2.2.1

local instance kleinRight : MulAction KG RY where
  smul := actY
  one_smul := action_laws.2.1
  mul_smul := action_laws.2.2.2

/-- Four group elements, all self-inverse, and the first action is regular
on the four left-summand points. -/
theorem klein_regular_part :
    Fintype.card KG = 4 ∧ (∀ g : KG, g * g = 1) ∧
    (∀ a b : KG, ∃ g : KG, actX g (.inl a) = .inl b) ∧
    (∀ g a : KG, actX g (.inl a) = .inl a → g = (false,false)) := by decide

/-- Each right-action tag specifies a two-point orbit; the stabilizers
for distinct tags genuinely differ in the named group. -/
theorem klein_three_distinct_orbits :
    (∀ p q : RY, (∃ g : KG, actY g p = q) ↔ p.1 = q.1) ∧
    (∀ i j : Fin 3, i ≠ j → ∃ g : KG,
      actY g (i,false) = (i,false) ∧ actY g (j,false) ≠ (j,false)) := by decide

private theorem natCardSubtypeFilter {S : Type} [Fintype S]
    (p : S → Prop) [DecidablePred p] :
    Nat.card { x // p x } = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem klein_character_exact :
    (∀ g : KG, character KG LX g = if g = (false,false) then 6 else 2) ∧
    (∀ g : KG, character KG RY g = if g = (false,false) then 6 else 2) := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · change Nat.card { x : LX // actX g x = x } = _
    rw [natCardSubtypeFilter]; exact character_values.1 g
  · change Nat.card { y : RY // actY g y = y } = _
    rw [natCardSubtypeFilter]; exact character_values.2 g

theorem klein_global_fixed_counts :
    Nat.card (fixedPoints KG LX) = 2 ∧ Nat.card (fixedPoints KG RY) = 0 := by
  constructor
  · change Nat.card { x : LX // ∀ g : KG, actX g x = x } = _
    rw [natCardSubtypeFilter]
    decide
  · rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun ⟨y,hy⟩ => no_global_fixed_right ⟨y,hy⟩⟩

/-- Exactly indistinguishable via all diagonal comparators, even though
the globally fixed-point counts differ. -/
theorem klein_orbit_counterexample :
    (∀ (T : Type) [MulAction KG T] [Finite T],
      orbits KG (LX × T) = orbits KG (RY × T)) ∧
    Nat.card (fixedPoints KG LX) ≠ Nat.card (fixedPoints KG RY) ∧
    (¬ ∃ e : LX ≃ RY, ∀ (g : KG) x, e (g • x) = g • e x) := by
  refine ⟨(all_comparators_iff KG LX RY).mpr (fun g => ?_), ?_, ?_⟩
  · rw [klein_character_exact.1, klein_character_exact.2]
  · rw [klein_global_fixed_counts.1, klein_global_fixed_counts.2]
    decide
  · rintro ⟨e,he⟩
    exact no_equivariant_map ⟨e,fun g x => he g x⟩

end Klein
end GSD34.DiagonalOrbits
