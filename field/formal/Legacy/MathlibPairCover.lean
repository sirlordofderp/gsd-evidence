import MathlibBinaryCover

namespace UCFH.PairCover

abbrev Bit := ZMod 2
variable {V I : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]
variable [Fintype I] [DecidableEq I]

def pairTests (I : Type*) [Fintype I] [DecidableEq I] : Finset (I × I) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

theorem pair_test_bound : (pairTests I).card ≤ Fintype.card I * Fintype.card I := by
  calc
    _ ≤ (Finset.univ : Finset (I × I)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by simp

def signature (forms : I → V →ₗ[Bit] Bit) (probes : List V) (i : I) : List Bit :=
  probes.map (fun x => forms i x)

theorem equal_maps_on_list {A B : Type*} (f g : A → B) (xs : List A)
    (h : xs.map f = xs.map g) : ∀ a ∈ xs, f a = g a := by
  induction xs with
  | nil =>
    intro a ha
    simp at ha
  | cons b bs ih =>
    change f b :: bs.map f = g b :: bs.map g at h
    obtain ⟨hh, ht⟩ := List.cons.inj h
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      exact hh
    · exact ih ht a ha

theorem separate_pairs (forms : I → V →ₗ[Bit] Bit)
    (inj : Function.Injective forms) (k : ℕ)
    (bound : (pairTests I).card < 2^k) :
    ∃ probes : List V, probes.length ≤ k ∧ Function.Injective (signature forms probes) := by
  let diff : I × I → V →ₗ[Bit] Bit := fun p => forms p.1 - forms p.2
  have nonzero : ∀ p ∈ pairTests I, diff p ≠ 0 := by
    intro p hp hz
    have hn : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact hn (inj (sub_eq_zero.mp hz))
  obtain ⟨probes, hlen, covered⟩ :=
    UCFH.BinaryCover.binary_short_cover (pairTests I) diff nonzero k bound
  refine ⟨probes, hlen, ?_⟩
  intro i j he
  by_contra hne
  have hp : (i,j) ∈ pairTests I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  obtain ⟨x, hx, hhit⟩ := covered (i,j) hp
  have hvalues : forms i x = forms j x :=
    equal_maps_on_list (fun v => forms i v) (fun v => forms j v) probes he x hx
  change forms i x - forms j x = 1 at hhit
  rw [hvalues, sub_self] at hhit
  exact zero_ne_one hhit

theorem separate_pairs_square_bound (forms : I → V →ₗ[Bit] Bit)
    (inj : Function.Injective forms) (k : ℕ)
    (bound : Fintype.card I * Fintype.card I < 2^k) :
    ∃ probes : List V, probes.length ≤ k ∧ Function.Injective (signature forms probes) :=
  separate_pairs forms inj k (lt_of_le_of_lt (pair_test_bound (I := I)) bound)

#print axioms pair_test_bound
#print axioms equal_maps_on_list
#print axioms separate_pairs
#print axioms separate_pairs_square_bound

end UCFH.PairCover
