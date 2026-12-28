import Mathlib.Tactic

namespace Review.Cells
noncomputable section
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
def mass (v : A → J → ℝ) (a : A) := ∑ j, v a j
def atom (v : A → J → ℝ) (a : A) (j : J) := v a j / mass v a
def moment (v : A → J → ℝ) (i j : J) := ∑ a, v a i * v a j

theorem simplex (v : A → J → ℝ) (nonneg : ∀ a j, 0 ≤ v a j)
    (pos : ∀ a, 0 < mass v a) (a : A) :
    (∀ j, 0 ≤ atom v a j) ∧ (∑ j, atom v a j) = 1 := by
  refine ⟨fun j => div_nonneg (nonneg a j) (pos a).le,?_⟩
  unfold atom
  rw [← Finset.sum_div]
  exact div_self (pos a).ne'

theorem first (v : A → J → ℝ) (pos : ∀ a, 0 < mass v a)
    (μ : J → ℝ) (m : ∀ i, ∑ j, moment v i j = μ i) (i : J) :
    (∑ a, (mass v a)^2 * atom v a i) = μ i := by
  rw [← m i]
  unfold moment
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  change (mass v a)^2 * (v a i / mass v a) = v a i * mass v a
  have z := (pos a).ne'
  field_simp
  ring

theorem weights (v : A → J → ℝ) (nonneg : ∀ a j, 0 ≤ v a j)
    (pos : ∀ a, 0 < mass v a) (μ : J → ℝ)
    (m : ∀ i, ∑ j, moment v i j = μ i) (h : ∑ i, μ i = 1) :
    ∑ a, (mass v a)^2 = 1 := by
  rw [← h]
  simp_rw [← first v pos μ m]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum,(simplex v nonneg pos a).2,mul_one]

theorem second (v : A → J → ℝ) (pos : ∀ a, 0 < mass v a) (i j : J) :
    (∑ a, (mass v a)^2 * atom v a i * atom v a j) = moment v i j := by
  apply Finset.sum_congr rfl
  intro a _
  unfold atom
  have z := (pos a).ne'
  field_simp
  ring

theorem joint_port (v : A → J → ℝ) (nonneg : ∀ a j, 0 ≤ v a j) (i j : J) :
    0 < moment v i j ↔ ∃ a, 0 < v a i ∧ 0 < v a j := by
  constructor
  · intro p
    by_contra! bad
    apply (not_le.mpr p)
    apply Finset.sum_nonpos
    intro a _
    rcases (nonneg a i).eq_or_lt with e|h
    · rw [← e,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos h.le (bad a h)
  · rintro ⟨a,h,k⟩
    exact lt_of_lt_of_le (mul_pos h k)
      (Finset.single_le_sum (f := fun b => v b i * v b j)
       (fun b _ => mul_nonneg (nonneg b i) (nonneg b j)) (Finset.mem_univ a))

theorem glue (x : A → ℝ) (y : B → ℝ) (t : ℝ)
    (hx : ∑ a, x a = t) (hy : ∑ b, y b = t) (ht : 0 < t) :
    (∀ a, (∑ b, x a * y b / t) = x a) ∧
    (∀ b, (∑ a, x a * y b / t) = y b) := by
  constructor
  · intro a
    rw [← Finset.sum_div,← Finset.mul_sum,hy,mul_div_cancel_right₀ _ ht.ne']
  · intro b
    rw [← Finset.sum_div,← Finset.sum_mul,hx,mul_comm,mul_div_cancel_right₀ _ ht.ne']

#print axioms simplex
#print axioms first
#print axioms weights
#print axioms second
#print axioms joint_port
#print axioms glue
end
end Review.Cells
