import MathlibWeightedCentroid

open scoped BigOperators

namespace UCFH.Wave76

universe u v w
variable {X : Type u} {Y : Type v} {L : Type w}
variable [Fintype Y] [Fintype L] [DecidableEq Y]

def RowStochastic {A B : Type*} [Fintype B] (AtoB : A → B → ℚ) : Prop :=
  (∀ a b, 0 ≤ AtoB a b) ∧ (∀ a, (∑ b : B, AtoB a b) = 1)

def channelProduct (E : X → L → ℚ) (D : L → Y → ℚ) (x : X) (y : Y) : ℚ :=
  ∑ i : L, E x i * D i y

theorem normalize_factorization (y₀ : Y) (M : X → Y → ℚ)
    (E : X → L → ℚ) (D : L → Y → ℚ)
    (hM : RowStochastic M)
    (hE : ∀ x i, 0 ≤ E x i) (hD : ∀ i y, 0 ≤ D i y)
    (fac : ∀ x y, M x y = channelProduct E D x y) :
    ∃ (E' : X → L → ℚ) (D' : L → Y → ℚ),
      RowStochastic E' ∧ RowStochastic D' ∧
        ∀ x y, M x y = channelProduct E' D' x y := by
  let s : L → ℚ := fun i => ∑ y : Y, D i y
  let E' : X → L → ℚ := fun x i => E x i * s i
  let D' : L → Y → ℚ := fun i y =>
    if s i = 0 then (if y = y₀ then 1 else 0) else D i y / s i
  have hs (i : L) : 0 ≤ s i := Finset.sum_nonneg (fun y _ => hD i y)
  have hzero (i : L) (h : s i = 0) (y : Y) : D i y = 0 := by
    by_contra hn
    have hpos : 0 < s i := by
      apply Finset.sum_pos'
      · intro j _
        exact hD i j
      · exact ⟨y, Finset.mem_univ y, lt_of_le_of_ne (hD i y) (Ne.symm hn)⟩
    rw [h] at hpos
    exact (lt_irrefl (0 : ℚ)) hpos
  have En : RowStochastic E' := by
    refine ⟨fun x i => mul_nonneg (hE x i) (hs i), ?_⟩
    intro x
    change (∑ i : L, E x i * ∑ y : Y, D i y) = 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ y : Y, channelProduct E D x y) = 1
    simp_rw [← fac x]
    exact hM.2 x
  have Dn : RowStochastic D' := by
    constructor
    · intro i y
      by_cases h : s i = 0
      · simp only [D', if_pos h]
        split <;> norm_num
      · simpa only [D', if_neg h] using div_nonneg (hD i y) (hs i)
    · intro i
      by_cases h : s i = 0
      · simp only [D', if_pos h]
        rw [Finset.sum_eq_single y₀]
        · simp
        · intro y _ hy
          simp [hy]
        · intro hmem
          exact (hmem (Finset.mem_univ y₀)).elim
      · simp only [D', if_neg h, div_eq_mul_inv, ← Finset.sum_mul]
        change s i * (s i)⁻¹ = 1
        rw [mul_comm, inv_mul_cancel h]
  refine ⟨E', D', En, Dn, ?_⟩
  intro x y
  rw [fac x y]
  unfold channelProduct
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : s i = 0
  · simp [E', D', h, hzero i h y]
  · change E x i * D i y = E x i * s i * (if s i = 0 then _ else D i y / s i)
    rw [if_neg h]
    field_simp [h]
    ring

#print axioms normalize_factorization

end UCFH.Wave76
