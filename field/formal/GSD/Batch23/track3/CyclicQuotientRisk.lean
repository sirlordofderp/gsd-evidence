import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace GSD.B23.CyclicQuotientRisk

/-- Nontrivial unit character over a full period: its centered squared
loss sums exactly to g times (the common radius squared plus center squared). -/
theorem fiber_sum_sq (g : ℕ) (hg : 0 < g) (q a z : ℂ)
    (hpow : q^g = 1) (hn : q ≠ 1) :
    (∑ j ∈ Finset.range g, Complex.normSq (a*q^j-z)) =
      (g : ℝ) * (Complex.normSq a + Complex.normSq z) := by
  have hs : (∑ j ∈ Finset.range g, q^j) = 0 := by
    have h := geom_sum_mul q g
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)
  have hcross : (∑ j ∈ Finset.range g, (a * q^j * (starRingEnd ℂ) z).re) = 0 := by
    simp only [← Complex.coe_reAddGroupHom, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      hs, mul_zero, zero_mul, map_zero]
  have hunit := Complex.norm_eq_one_of_pow_eq_one hpow hg.ne'
  have hterm (j : ℕ) : Complex.normSq (a * q^j) = Complex.normSq a := by
    simp [Complex.normSq_eq_norm_sq, norm_mul, norm_pow, hunit]
  simp only [Complex.normSq_sub, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
    mul_zero, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact worst error threshold for a supplied mode on one cyclic fiber.
The amplitude a includes any phase and any calibrated temporal attenuation. -/
theorem fiber_budget_iff (g k : ℕ) (hg : 0 < g) (ζ a : ℂ)
    (hζ : IsPrimitiveRoot ζ g) (ε : ℝ) (hε : 0 ≤ ε) :
    (∃ z : ℂ, ∀ j < g, ‖a*(ζ^k)^j-z‖ ≤ ε) ↔ (g ∣ k ∨ ‖a‖ ≤ ε) := by
  let q := ζ^k
  change (∃ z : ℂ, ∀ j < g, ‖a*q^j-z‖ ≤ ε) ↔ _
  have hw : q^g = 1 := by
    dsimp [q]
    rw [← pow_mul, Nat.mul_comm k g, pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := Complex.norm_eq_one_of_pow_eq_one hw hg.ne'
  by_cases hd : g ∣ k
  · have hh : q = 1 := (hζ.pow_eq_one_iff_dvd k).mpr hd
    constructor
    · intro _; exact Or.inl hd
    · intro _; exact ⟨a, fun j _ => by simpa [hh] using hε⟩
  · have hn : q ≠ 1 := fun h => hd ((hζ.pow_eq_one_iff_dvd k).mp h)
    constructor
    · rintro ⟨z,hz⟩
      right
      have hs : (∑ j ∈ Finset.range g, Complex.normSq (a*q^j-z)) ≤
          ∑ _j ∈ Finset.range g, ε^2 := by
        apply Finset.sum_le_sum; intro j hj
        rw [Complex.normSq_eq_norm_sq]
        have hl := hz j (Finset.mem_range.mp hj)
        exact pow_le_pow_left (norm_nonneg _) hl _
      rw [fiber_sum_sq g hg q a z hw hn, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hc : (0 : ℝ) < (g:ℝ) := by exact_mod_cast hg
      have hr := (mul_le_mul_left hc).mp hs
      have hsq : ‖a‖^2 ≤ ε^2 := by
        rw [← Complex.normSq_eq_norm_sq]
        linarith [Complex.normSq_nonneg z]
      simpa [abs_of_nonneg (norm_nonneg a)] using (abs_le_of_sq_le_sq hsq hε)
    · rintro (hd' | he)
      · exact (hd hd').elim
      · exact ⟨0, fun j _ => by simpa [norm_mul, norm_pow, hunit] using he⟩

/-- For g dividing N, stepping by N/g through a fiber yields the order-g
root. This theorem specializes the budget to an actual quotient fiber. -/
theorem quotient_fiber_budget (N g k r : ℕ) (hN : 0 < N) (hg : 0 < g) (hd : g ∣ N)
    (ζ a : ℂ) (hζ : IsPrimitiveRoot ζ N) (ε : ℝ) (hε : 0 ≤ ε) :
    (∃ z : ℂ, ∀ j < g, ‖a*ζ^(k*(r+(N/g)*j))-z‖ ≤ ε) ↔ (g ∣ k ∨ ‖a‖ ≤ ε) := by
  have hprod : N = (N/g)*g := by rw [Nat.mul_comm, Nat.mul_div_cancel' hd]
  have hp := IsPrimitiveRoot.pow hN hζ hprod
  have he (j : ℕ) : a * ζ^(k*(r+(N/g)*j)) =
      (a * ζ^(k*r))*((ζ^(N/g))^k)^j := by
    rw [Nat.mul_add, pow_add, mul_assoc, ← pow_mul, ← pow_mul]
    congr 3
    ac_rfl
  have hm : ‖a * ζ^(k*r)‖ = ‖a‖ := by
    simp [norm_mul, norm_pow, hζ.norm'_eq_one hN.ne']
  simp_rw [he]
  rw [fiber_budget_iff g k hg (ζ^(N/g)) (a * ζ^(k*r)) hp ε hε, hm]

/-- Critical modes are separately provided by the calibrated error contract. -/
def divisor (N : ℕ) (critical : Finset ℕ) : ℕ := Nat.gcd N (critical.gcd id)

theorem admissible_iff (N g : ℕ) (critical : Finset ℕ) :
    (g ∣ N ∧ ∀ k ∈ critical, g ∣ k) ↔ g ∣ divisor N critical := by
  simp [divisor, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]

theorem quotient_state_floor (N g : ℕ) (hN : 0 < N) (hg : 0 < g) (critical : Finset ℕ)
    (h : g ∣ N ∧ ∀ k ∈ critical, g ∣ k) :
    (divisor N critical ∣ N ∧ ∀ k ∈ critical, divisor N critical ∣ k) ∧
      N / divisor N critical ≤ N/g := by
  refine ⟨(admissible_iff ..).mpr dvd_rfl, ?_⟩
  have hd := (admissible_iff ..).mp h
  apply Nat.div_le_div_left
  · have hpos : 0 < divisor N critical := by
      unfold divisor
      exact Nat.gcd_pos_of_pos_left _ hN
    exact Nat.le_of_dvd hpos hd
  · exact hg

/-- Select exactly the Fourier modes whose supplied amplitude exceeds tolerance. -/
noncomputable def criticalModes {I : Type*} (T : Finset I) (mode : I → ℕ)
    (amp : I → ℂ) (ε : ℝ) : Finset ℕ :=
  (T.filter (fun i => ε < ‖amp i‖)).image mode

theorem menu_budget_iff {I : Type*} (N g : ℕ) (hN : 0 < N) (hg : 0 < g) (hd : g ∣ N)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N) (T : Finset I) (k : I → ℕ) (amp : I → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ t ∈ T, ∀ r : ℕ, ∃ z : ℂ, ∀ j < g,
      ‖amp t*ζ^(k t * (r+(N/g)*j))-z‖ ≤ ε) ↔
      g ∣ divisor N (criticalModes T k amp ε) := by
  rw [← admissible_iff]
  constructor
  · intro h
    refine ⟨hd, ?_⟩
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ht, hlarge⟩ := Finset.mem_filter.mp ht
    exact ((quotient_fiber_budget N g (k t) 0 hN hg hd ζ (amp t) hζ ε hε).mp
      (h t ht 0)).resolve_right (not_le.mpr hlarge)
  · rintro ⟨_,h⟩ t ht r
    apply (quotient_fiber_budget N g (k t) r hN hg hd ζ (amp t) hζ ε hε).mpr
    by_cases hsmall : ‖amp t‖ ≤ ε
    · exact Or.inr hsmall
    · exact Or.inl (h (k t) (Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨ht,lt_of_not_ge hsmall⟩,rfl⟩))

theorem refinement_state_count (N g : ℕ) (hd : g ∣ N) (hg : 0 < g)
    (newCritical : Finset ℕ) :
    N / divisor g newCritical = (N/g) * (g / divisor g newCritical) := by
  have hd' : divisor g newCritical ∣ g := Nat.gcd_dvd_left _ _
  apply Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_left _ hg)
  change N = (N/g) * (g/divisor g newCritical) * divisor g newCritical
  rw [mul_assoc, Nat.div_mul_cancel hd', Nat.div_mul_cancel hd]

end GSD.B23.CyclicQuotientRisk
