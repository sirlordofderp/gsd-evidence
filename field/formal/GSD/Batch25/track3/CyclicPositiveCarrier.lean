import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators ComplexConjugate
open Complex Finset

namespace GSD.B25.CyclicPositiveCarrier

/-- At a maximal-modulus coordinate of a unit-modulus mode of a stochastic
kernel, every positive successor carries exactly the rotated value. -/
theorem positive_edge_rotation {m : ℕ} {K : Fin m → Fin m → ℝ}
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i, ∑ j, K i j = 1)
    {ζ : ℂ} (hz : ‖ζ‖ = 1) {f : Fin m → ℂ}
    (he : ∀ i, ∑ j, ((K i j : ℝ) : ℂ)*f j = ζ*f i)
    {i j : Fin m} (hmax : ∀ k, Complex.normSq (f k) ≤ Complex.normSq (f i))
    (hij : 0 < K i j) : f j = ζ*f i := by
  let w := ζ*f i
  have hw : Complex.normSq w = Complex.normSq (f i) := by
    simp [w, Complex.normSq_mul, Complex.normSq_eq_norm_sq, hz, norm_mul]
  have hcross : (∑ k, K i k * (f k * conj w).re) = Complex.normSq w := calc
    _ = (∑ k, ((K i k : ℝ) : ℂ) * (f k * conj w)).re := by
      symm
      change Complex.reAddGroupHom (∑ k, ((K i k : ℝ) : ℂ) * (f k * conj w)) = _
      rw [map_sum]
      simp [Complex.reAddGroupHom, Complex.mul_re]
    _ = ((∑ k, ((K i k : ℝ) : ℂ) * f k) * conj w).re := by
      rw [sum_mul]; simp_rw [mul_assoc]
    _ = _ := by
      rw [he, ← show w = ζ*f i from rfl, Complex.mul_conj, Complex.ofReal_re]
  have hsum : (∑ k, K i k * Complex.normSq (f k-w)) ≤ 0 := calc
    _ = (∑ k, K i k * Complex.normSq (f k)) - Complex.normSq w := by
      simp_rw [Complex.normSq_sub]
      calc
        _ = (∑ k, K i k * Complex.normSq (f k)) +
            (∑ k, K i k) * Complex.normSq w - 2 * (∑ k, K i k * (f k * conj w).re) := by
              simp_rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
              apply sum_congr rfl
              intro k _
              ring
        _ = _ := by rw [hs, hcross]; ring
    _ ≤ 0 := by
      apply sub_nonpos.mpr
      calc
        _ ≤ ∑ k, K i k * Complex.normSq (f i) :=
          sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hmax k) (hk i k))
        _ = _ := by rw [← sum_mul, hs, one_mul, hw]
  have hterm : K i j * Complex.normSq (f j-w) ≤ 0 :=
    (single_le_sum (f := fun k => K i k * Complex.normSq (f k-w))
      (fun k _ => mul_nonneg (hk i k) (Complex.normSq_nonneg _))
      (mem_univ j)).trans hsum
  have hh : Complex.normSq (f j-w) = 0 := by
    by_contra h
    exact (not_lt_of_ge hterm) (mul_pos hij (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm h)))
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hh)

/-- A supplied primitive unit-modulus eigenmode forces at least its order in
positive stochastic states. No irreducibility or phase-deterministic kernel is assumed. -/
theorem carrier_floor {m N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {K : Fin m → Fin m → ℝ} (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i, ∑ j, K i j = 1)
    {f : Fin m → ℂ} (hf : ∃ i, f i ≠ 0)
    (he : ∀ i, ∑ j, ((K i j : ℝ) : ℂ)*f j = ζ*f i) : N ≤ m := by
  classical
  obtain ⟨i0, hi0⟩ := hf
  obtain ⟨a, _, hamax⟩ := exists_max_image univ (fun i => Complex.normSq (f i)) ⟨i0, mem_univ i0⟩
  have hmax : ∀ j, Complex.normSq (f j) ≤ Complex.normSq (f a) := fun j => hamax j (mem_univ j)
  have hfa : f a ≠ 0 := by
    intro hz
    have ha := hmax i0
    rw [hz, map_zero] at ha
    exact hi0 (Complex.normSq_eq_zero.mp (le_antisymm ha (Complex.normSq_nonneg _)))
  have hz := hζ.norm'_eq_one hN.ne'
  let S := {i : Fin m // Complex.normSq (f i) = Complex.normSq (f a)}
  have step (i : S) : ∃ j : S, f j.val = ζ*f i.val := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < K i.val j := by
      by_contra h
      push_neg at h
      have hno : ∑ j, K i.val j ≤ 0 := sum_nonpos fun j _ => h j
      rw [hs] at hno
      norm_num at hno
    have hm : ∀ j, Complex.normSq (f j) ≤ Complex.normSq (f i.val) := by
      intro j; rw [i.property]; exact hmax j
    have hjr := positive_edge_rotation hk hs hz he hm hj
    have hjm : Complex.normSq (f j) = Complex.normSq (f a) := by
      rw [hjr, Complex.normSq_mul, Complex.normSq_eq_norm_sq ζ, hz, one_pow, one_mul, i.property]
    exact ⟨⟨j,hjm⟩, hjr⟩
  choose next hnext using step
  let walk (n : ℕ) : S := (next^[n]) ⟨a, rfl⟩
  have hw (n : ℕ) : f (walk n).val = ζ^n*f a := by
    induction n with
    | zero => simp [walk]
    | succ n ih =>
      change f ((next^[n.succ]) ⟨a, rfl⟩).val = _
      rw [Function.iterate_succ_apply']
      change f (next (walk n)).val = _
      rw [hnext, ih, pow_succ]
      ring
  have hζ0 : ζ ≠ 0 := by
    intro hz0; simp [hz0] at hz
  let visit (t : Fin N) : Fin m := (walk t.val).val
  have hl (u v : Fin N) (hl : u.val < v.val) : visit u ≠ visit v := by
    intro hv
    change (walk u.val).val = (walk v.val).val at hv
    have hv' := congrArg f hv
    rw [hw, hw] at hv'
    have hpow := mul_right_cancel₀ hfa hv'
    have hvsum : v.val = u.val + (v.val-u.val) := by omega
    conv_rhs at hpow => rw [hvsum, pow_add]
    have h1 : ζ^(v.val-u.val) = 1 :=
      (mul_left_cancel₀ (pow_ne_zero u.val hζ0) ((mul_one _).trans hpow)).symm
    have hsmall : v.val-u.val < N := by omega
    have hpos : 0 < v.val-u.val := by omega
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd hpos ((hζ.pow_eq_one_iff_dvd _).mp h1))
  have hinj : Function.Injective visit := by
    intro u v hv
    rcases lt_trichotomy u.val v.val with h|h|h
    · exact False.elim (hl u v h hv)
    · exact Fin.ext h
    · exact False.elim (hl v u h hv.symm)
  simpa using Fintype.card_le_of_injective visit hinj

/-- Exact zero diagonal and strictly positive off-diagonal products require
distinct left support indicators, giving a powers-of-two count for static tasks. -/
theorem static_support_floor {n r : ℕ} {A : Fin n → Fin r → ℝ} {B : Fin r → Fin n → ℝ}
    (ha : ∀ i k, 0 ≤ A i k) (hb : ∀ k j, 0 ≤ B k j)
    (hd : ∀ i, ∑ k, A i k * B k i = 0)
    (ho : ∀ i j, i ≠ j → 0 < ∑ k, A i k * B k j) : n ≤ 2^r := by
  classical
  let code (i : Fin n) (k : Fin r) : Bool := decide (0 < A i k)
  have hx : Function.Injective code := by
    intro i j he
    by_contra hn
    obtain ⟨k, hp⟩ : ∃ k, 0 < A i k * B k j := by
      by_contra h
      push_neg at h
      exact (not_lt_of_ge (sum_nonpos fun k _ => h k)) (ho i j hn)
    have hB : B k j ≠ 0 := by
      intro hz; simp [hz] at hp
    have hA : 0 < A i k := by
      exact lt_of_le_of_ne (ha i k) (by intro hz; simp [← hz] at hp)
    have hAj : A j k = 0 := by
      have hD := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (ha j k) (hb k j))).mp (hd j)
      exact (mul_eq_zero.mp (hD k (mem_univ k))).resolve_right hB
    have hck := congrFun he k
    simp [code, hA, hAj] at hck
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hx

end GSD.B25.CyclicPositiveCarrier
