import MathlibRobustDecoder

namespace UCFH.RobustLinear
open UCFH.BinaryCover UCFH.RobustCounting

variable {V I : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

theorem robust_catalog_separates (forms : I → V →ₗ[Bit] Bit)
    (D : Finset (V →ₗ[Bit] Bit)) (hn : ∀ g ∈ D, g ≠ 0)
    (hc : ∀ i j, i ≠ j → forms i - forms j ∈ D) (k e : ℕ)
    (bound : D.card * binomialTail k (2*e+1) < 2^k) :
    ∃ p : List V, p.length = k ∧ ∀ i j, i ≠ j →
      2*e+1 ≤ dist (p.map (forms i)) (p.map (forms j)) := by
  obtain ⟨p, hp, hcount⟩ := binary_robust_catalog D (fun g => g) hn k (2*e+1) bound
  refine ⟨p, hp, ?_⟩
  intro i j hij
  rw [dist_map]
  have h := hcount (forms i - forms j) (hc i j hij)
  have hpred : (fun x => decide ((forms i - forms j) x = 1)) =
      (fun x => decide (forms i x ≠ forms j x)) := by
    funext x
    have he : ((forms i - forms j) x = 1) = (forms i x ≠ forms j x) :=
      propext (bit_sub_one_iff_ne (forms i x) (forms j x))
    exact Bool.decide_congr (Iff.of_eq he)
  rw [hpred] at h
  exact h

theorem robust_catalog_unique (forms : I → V →ₗ[Bit] Bit)
    (D : Finset (V →ₗ[Bit] Bit)) (hn : ∀ g ∈ D, g ≠ 0)
    (hc : ∀ i j, i ≠ j → forms i - forms j ∈ D) (k e : ℕ)
    (bound : D.card * binomialTail k (2*e+1) < 2^k) :
    ∃ p : List V, p.length = k ∧
      ∀ received : List Bit, received.length = k → ∀ i j : I,
        dist (p.map (forms i)) received ≤ e →
        dist (p.map (forms j)) received ≤ e → i = j := by
  obtain ⟨p, hl, hs⟩ := robust_catalog_separates forms D hn hc k e bound
  refine ⟨p, hl, ?_⟩
  intro received hr i j hi hj
  exact unique_within_radius (fun a => p.map (forms a)) e hs received i j
    (by simp [hl, hr]) (by simp [hl, hr]) hi hj

variable [Fintype I]

noncomputable def distinctDifferences (forms : I → V →ₗ[Bit] Bit) :
    Finset (V →ₗ[Bit] Bit) := by
  classical
  exact ((Finset.univ : Finset (I × I)).filter fun ij => ij.1 ≠ ij.2).image
    (fun ij => forms ij.1 - forms ij.2)

theorem distinctDifferences_nonzero (forms : I → V →ₗ[Bit] Bit)
    (inj : Function.Injective forms) {g : V →ₗ[Bit] Bit}
    (hg : g ∈ distinctDifferences forms) : g ≠ 0 := by
  classical
  unfold distinctDifferences at hg
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
  intro hz
  exact (Finset.mem_filter.mp ht).2 (inj (sub_eq_zero.mp hz))

theorem distinctDifferences_covers (forms : I → V →ₗ[Bit] Bit) (i j : I)
    (hij : i ≠ j) : forms i - forms j ∈ distinctDifferences forms := by
  classical
  unfold distinctDifferences
  exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

theorem robust_distinct_unique (forms : I → V →ₗ[Bit] Bit)
    (inj : Function.Injective forms) (k e : ℕ)
    (bound : (distinctDifferences forms).card * binomialTail k (2*e+1) < 2^k) :
    ∃ p : List V, p.length = k ∧
      ∀ received : List Bit, received.length = k → ∀ i j : I,
        dist (p.map (forms i)) received ≤ e →
        dist (p.map (forms j)) received ≤ e → i = j :=
  robust_catalog_unique forms (distinctDifferences forms)
    (fun _ hg => distinctDifferences_nonzero forms inj hg)
    (distinctDifferences_covers forms) k e bound

#print axioms robust_catalog_separates
#print axioms robust_catalog_unique
#print axioms distinctDifferences_nonzero
#print axioms distinctDifferences_covers
#print axioms robust_distinct_unique

end UCFH.RobustLinear
