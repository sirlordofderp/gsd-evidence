import PosteriorClass

/-! BRG-049: finite classical grouping at a fixed positive slot baseline.
The support-compatible coupling is characterized; its connection with minimum
relative entropy is not assumed to be a theorem of this module. -/
noncomputable section
namespace GSD35.BaselineSlots
open scoped BigOperators
variable {Z Y C X : Type*} [Fintype Z] [Fintype Y] [DecidableEq C]

/-- Total mass of one named class. -/
def mass {A : Type*} [Fintype A] (a : A → C) (p : A → ℝ) (c : C) : ℝ :=
  ∑ i, if a i = c then p i else 0

/-- Nonnegative joint weights with the given slot and output marginals, with
no transition between different classes. -/
def Compatible (b : Z → C) (a : Y → C) (π : Z → ℝ) (q : Y → ℝ)
    (J : Z → Y → ℝ) : Prop :=
  (∀ z y, 0 ≤ J z y) ∧ (∀ z, ∑ y, J z y = π z) ∧ (∀ y, ∑ z, J z y = q y) ∧
  ∀ z y, b z ≠ a y → J z y = 0

theorem grouping_necessary (b : Z → C) (a : Y → C) (π : Z → ℝ) (q : Y → ℝ)
    (J : Z → Y → ℝ) (h : Compatible b a π q J) (c : C) :
    mass b π c = mass a q c := by
  rcases h with ⟨_,hr,hc,hs⟩
  calc
    mass b π c = ∑ z, ∑ y, if b z = c then J z y else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : b z = c <;> simp [h, hr]
    _ = ∑ y, ∑ z, if b z = c then J z y else 0 := Finset.sum_comm
    _ = ∑ y, ∑ z, if a y = c then J z y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      by_cases hbc : b z = c <;> by_cases hac : a y = c <;> simp [hbc,hac]
      · exact hs z y (by intro h; exact hac (h.symm.trans hbc))
      · exact (hs z y (by intro h; exact hbc (h.trans hac))).symm
    _ = mass a q c := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : a y = c <;> simp [h, hc]

/-- Inside a class, use the product of its marginals divided by its mass. -/
def split (b : Z → C) (a : Y → C) (π : Z → ℝ) (q : Y → ℝ) (z : Z) (y : Y) : ℝ :=
  if b z = a y then π z * q y / mass a q (a y) else 0

theorem split_compatible (b : Z → C) (a : Y → C) (π : Z → ℝ) (q : Y → ℝ)
    (hp : ∀ z, 0 ≤ π z) (hq : ∀ y, 0 ≤ q y) (hm : ∀ c, 0 < mass a q c)
    (hg : ∀ c, mass b π c = mass a q c) : Compatible b a π q (split b a π q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z y
    unfold split
    split_ifs
    · exact div_nonneg (mul_nonneg (hp z) (hq y)) (hm _).le
    · rfl
  · intro z
    calc
      ∑ y, split b a π q z y =
          ∑ y, (π z / mass a q (b z)) * (if a y = b z then q y else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : a y = b z
        · simp [split,h]; ring
        · simp [split,h,Ne.symm h]
      _ = (π z / mass a q (b z)) * mass a q (b z) := by rw [← Finset.mul_sum]; rfl
      _ = π z := div_mul_cancel₀ _ (hm _).ne'
  · intro y
    calc
      ∑ z, split b a π q z y =
          ∑ z, (q y / mass a q (a y)) * (if b z = a y then π z else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : b z = a y
        · simp [split,h]; ring
        · simp [split,h]
      _ = (q y / mass a q (a y)) * mass b π (a y) := by rw [← Finset.mul_sum]; rfl
      _ = q y := by rw [hg, div_mul_cancel₀ _ (hm _).ne']
  · intro z y h; simp [split,h]

theorem fixed_assignment_iff (b : Z → C) (a : Y → C) (π : Z → ℝ) (q : Y → ℝ)
    (hp : ∀ z, 0 ≤ π z) (hq : ∀ y, 0 ≤ q y) (hm : ∀ c, 0 < mass a q c) :
    (∃ J, Compatible b a π q J) ↔ ∀ c, mass b π c = mass a q c := by
  constructor
  · rintro ⟨J,h⟩; exact grouping_necessary b a π q J h
  · intro hg; exact ⟨_,split_compatible b a π q hp hq hm hg⟩

/-- Positive slot marginals make the label assignment derivable whenever all
positive output edges from any one slot agree on their output class. -/
theorem infer_slot_assignment (a : Y → C) (π : Z → ℝ) (q : Y → ℝ)
    (J : Z → Y → ℝ) (hp : ∀ z, 0 < π z) (nn : ∀ z y, 0 ≤ J z y)
    (hr : ∀ z, ∑ y, J z y = π z) (hc : ∀ y, ∑ z, J z y = q y)
    (same : ∀ z y y', 0 < J z y → 0 < J z y' → a y = a y') :
    ∃ b : Z → C, Compatible b a π q J ∧ ∀ c, mass b π c = mass a q c := by
  classical
  have good (z : Z) : ∃ y, 0 < J z y := by
    by_contra! hz
    have all0 : ∀ y, J z y = 0 := fun y => le_antisymm (hz y) (nn z y)
    have h := hr z
    simp [all0] at h
    exact (hp z).ne h
  choose pick hpos using good
  let b := fun z => a (pick z)
  have h : Compatible b a π q J := by
    refine ⟨nn,hr,hc,?_⟩
    intro z y hn
    by_contra ne
    exact hn (same z _ y (hpos z) (lt_of_le_of_ne (nn z y) (Ne.symm ne)))
  exact ⟨b,h,grouping_necessary b a π q J h⟩

/-- Explicit slot encoder and single common output sampler. -/
def encode (b : Z → C) (a : Y → C) (π : Z → ℝ) (q W : Y → ℝ) (z : Z) :=
  mass a W (b z) * (π z / mass a q (b z))
def decode (b : Z → C) (a : Y → C) (q : Y → ℝ) (z : Z) (y : Y) :=
  if b z = a y then q y / mass a q (a y) else 0

theorem output_reconstructed (b : Z → C) (a : Y → C) (π : Z → ℝ) (q W : Y → ℝ)
    (μ : ℝ) (v : C → ℝ) (hμ : 0 < μ) (hm : ∀ c, 0 < mass a q c)
    (hg : ∀ c, mass b π c = mass a q c)
    (post : ∀ y, μ * W y = v (a y) * q y) (y : Y) :
    ∑ z, encode b a π q W z * decode b a q z y = W y := by
  classical
  let c := a y
  let S := Finset.univ.filter (fun i => a i = c)
  have hmass (p : Y → ℝ) : mass a p c = ∑ j ∈ S, p j := by
    simp [mass, S, Finset.sum_ite]
  have same := GSD9.PosteriorClass.resampling S W q μ (v c) hμ
    (by rw [← hmass]; exact hm _) (fun j hj => by
      rw [post, (Finset.mem_filter.mp hj).2]) y (by simp [S,c])
  rw [← hmass, ← hmass] at same
  calc
    ∑ z, encode b a π q W z * decode b a q z y =
        ∑ z, ((mass a W c * (q y / mass a q c)) / mass a q c) *
          (if b z = c then π z else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : b z = c
      · simp [encode,decode,← show c = a y from rfl,h]; ring
      · simp [encode,decode,← show c = a y from rfl,h]
    _ = ((mass a W c * (q y / mass a q c)) / mass a q c) * mass b π c := by
      rw [← Finset.mul_sum]; rfl
    _ = W y := by rw [hg,div_mul_cancel₀ _ (hm _).ne',←same]

/-- It is the supplied slot baseline itself, not merely some slot law with the
same class totals, that is recovered under the original source prior. -/
theorem encoder_marginal [Fintype X] (b : Z → C) (a : Y → C) (π : Z → ℝ)
    (q : Y → ℝ) (W : X → Y → ℝ) (μ : X → ℝ)
    (hm : ∀ c, 0 < mass a q c) (mar : ∀ y, ∑ x, μ x * W x y = q y) (z : Z) :
    ∑ x, μ x * encode b a π q (W x) z = π z := by
  have agg (c : C) : ∑ x, μ x * mass a (W x) c = mass a q c := by
    simp_rw [mass, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : a y = c <;> simp [h, mar]
  calc
    _ = ∑ x, (μ x * mass a (W x) (b z)) * (π z / mass a q (b z)) := by
      simp [encode,mul_assoc]
    _ = (∑ x, μ x * mass a (W x) (b z)) * (π z / mass a q (b z)) :=
      (Finset.sum_mul _ _ _).symm
    _ = π z := by rw [agg]; field_simp [(hm _).ne']

/-- Sum over a partition commutes with weighting each class. -/
theorem aggregate_by_class {A : Type*} [Fintype A] [Fintype C]
    (a : A → C) (q : A → ℝ) (weight : C → ℝ) :
    ∑ c, weight c * mass a q c = ∑ y, weight (a y) * q y := by
  classical
  simp_rw [mass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [mul_ite]

theorem stochastic_rows [Fintype C] (b : Z → C) (a : Y → C) (π : Z → ℝ) (q W : Y → ℝ)
    (hp : ∀ z, 0 ≤ π z) (hq : ∀ y, 0 ≤ q y) (hw : ∀ y, 0 ≤ W y)
    (norm : ∑ y, W y = 1) (hm : ∀ c, 0 < mass a q c) (hg : ∀ c, mass b π c = mass a q c) :
    ((∀ z, 0 ≤ encode b a π q W z) ∧ ∑ z, encode b a π q W z = 1) ∧
      ∀ z, (∀ y, 0 ≤ decode b a q z y) ∧ ∑ y, decode b a q z y = 1 := by
  have hpos (c : C) : 0 ≤ mass a W c := Finset.sum_nonneg
    (fun y _ => ite_nonneg (hw y) le_rfl)
  refine ⟨⟨fun z => mul_nonneg (hpos _) (div_nonneg (hp z) (hm _).le),?_⟩,?_⟩
  · calc
      ∑ z, encode b a π q W z = ∑ z, (mass a W (b z) / mass a q (b z)) * π z := by
        apply Finset.sum_congr rfl
        intro z _; unfold encode; ring
      _ = ∑ c, (mass a W c / mass a q c) * mass b π c := (aggregate_by_class b π (fun c => mass a W c / mass a q c)).symm
      _ = ∑ c, (1:ℝ) * mass a W c := by
        apply Finset.sum_congr rfl; intro c _; rw [hg,div_mul_cancel₀ _ (hm _).ne',one_mul]
      _ = 1 := by simpa [norm] using aggregate_by_class a W (fun _ => 1)
  · intro z
    constructor
    · intro y
      unfold decode; exact ite_nonneg (div_nonneg (hq y) (hm _).le) le_rfl
    · calc
        ∑ y, decode b a q z y =
            ∑ y, (if a y = b z then q y else 0) / mass a q (b z) := by
          apply Finset.sum_congr rfl; intro y _
          by_cases h : a y = b z
          · simp [decode,h]
          · simp [decode,h,Ne.symm h]
        _ = mass a q (b z) / mass a q (b z) := by rw [← Finset.sum_div]; rfl
        _ = 1 := div_self (hm _).ne'

/-- With uniform weights the scaled mass is the actual number of slots. -/
theorem uniform_group_count {N : ℕ} (hN : 0 < N) (b : Fin N → C) (c : C) :
    mass b (fun _ => (1:ℝ)/N) c * N =
       ((Finset.univ.filter (fun z => b z = c)).card : ℝ) := by
  have nn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [mass, Finset.sum_ite, nsmul_eq_mul, nn, mul_assoc]

/-- Any natural counts with the prescribed total have a simultaneous allocation. -/
theorem allocate_counts [Fintype C] (n : C → ℕ) (N : ℕ) (tot : ∑ c, n c = N) :
    ∃ b : Fin N → C, ∀ c, (Finset.univ.filter (fun z => b z = c)).card = n c := by
  classical
  let e : Fin N ≃ (Σ c, Fin (n c)) := Fintype.equivOfCardEq (by simp [tot])
  refine ⟨fun z => (e z).1, ?_⟩
  intro c
  have counts := e.sum_comp (fun t => if t.1 = c then (1 : ℕ) else 0)
  calc
    _ = ∑ z, if (e z).1 = c then (1:ℕ) else 0 := by rw [Finset.sum_boole]; rfl
    _ = ∑ t : Σ i, Fin (n i), if t.1 = c then (1 : ℕ) else 0 := counts
    _ = ∑ d, ∑ _ : Fin (n d), if d = c then (1:ℕ) else 0 := Finset.sum_sigma _ _ _
    _ = n c := by simp [Finset.sum_ite_irrel]

theorem uniform_partition_iff [Fintype C] {N : ℕ} (hN : 0 < N) (m : C → ℝ)
    (norm : ∑ c, m c = 1) :
    (∃ b : Fin N → C, ∀ c, mass b (fun _ => (1:ℝ)/N) c = m c) ↔
    ∃ n : C → ℕ, ∀ c, m c * N = n c := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_, fun c => (hb c ▸ uniform_group_count hN b c :
      m c * N = ((Finset.univ.filter (fun z => b z = c)).card : ℝ))⟩
  · rintro ⟨n,h⟩
    have total : ∑ c, n c = N := by
      have hr : ∑ c, (n c : ℝ) = N := by simp_rw [← h]; rw [← Finset.sum_mul, norm, one_mul]
      exact_mod_cast hr
    obtain ⟨b,hb⟩ := allocate_counts n N total
    refine ⟨b,fun c => mul_right_cancel₀ hn ?_⟩
    rw [uniform_group_count hN, hb, h]

end GSD35.BaselineSlots
