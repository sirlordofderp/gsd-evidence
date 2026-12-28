import Mathlib.Tactic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! BRG-039. Finite real-valued marked experiments, with positive prior
and positive output masses; posterior entries may be zero. -/
namespace GSD37.MarkedBayes

open scoped BigOperators
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def Stochastic (W : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y, W x y = 1

def BayesColumns (W : X → Y → ℝ) (μ : X → ℝ) (p : Y → ℝ) : Y → X → ℝ :=
  fun y x => μ x * W x y / p y

def Channel (μ : X → ℝ) (p : Y → ℝ) (R : Y → X → ℝ) : X → Y → ℝ :=
  fun x y => p y * R y x / μ x

def ValidColumns (R : Y → X → ℝ) : Prop :=
  (∀ y x, 0 ≤ R y x) ∧ ∀ y, ∑ x, R y x = 1

def Admissible (μ : X → ℝ) (R : Y → X → ℝ) (p : Y → ℝ) : Prop :=
  (∀ y, 0 < p y) ∧ (∑ y, p y = 1) ∧ ∀ x, ∑ y, p y * R y x = μ x

def Direction (R : Y → X → ℝ) (d : Y → ℝ) : Prop :=
  (∑ y, d y = 0) ∧ ∀ x, ∑ y, d y * R y x = 0

def AffineIndependentColumns (R : Y → X → ℝ) : Prop :=
  ∀ d, Direction R d → d = 0

/-- A marked channel recovers its posterior vectors by Bayes. Their positive
marginal weights really do form the prior barycenter; the inverse formula
returns every original entry, including zeroes. -/
theorem read_marked_channel
    (W : X → Y → ℝ) (μ : X → ℝ) (p : Y → ℝ)
    (hμ : ∀ x, 0 < μ x) (hμsum : ∑ x, μ x = 1)
    (hp : ∀ y, 0 < p y) (hW : Stochastic W)
    (hm : ∀ y, ∑ x, μ x * W x y = p y) :
    ValidColumns (BayesColumns W μ p) ∧ Admissible μ (BayesColumns W μ p) p ∧
    Channel μ p (BayesColumns W μ p) = W := by
  have hb (x : X) (y : Y) :
      p y * BayesColumns W μ p y x = μ x * W x y := by
    unfold BayesColumns
    rw [mul_comm (p y), div_mul_cancel₀ _ (ne_of_gt (hp y))]
  refine ⟨⟨fun y x => div_nonneg (mul_nonneg (hμ x).le (hW.1 x y)) (hp y).le, ?_⟩,
    ⟨hp, ?_, ?_⟩, ?_⟩
  · intro y
    simp only [BayesColumns]
    rw [← Finset.sum_div, hm, div_self (ne_of_gt (hp y))]
  · simp_rw [← hm]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hW.2, mul_one]
    exact hμsum
  · intro x
    simp_rw [hb, ← Finset.mul_sum, hW.2, mul_one]
  · funext x y
    unfold Channel
    rw [hb, mul_comm (μ x), mul_div_cancel_right₀ _ (ne_of_gt (hμ x))]

/-- Conversely, every admissible positive solution of the barycenter
equations realizes exactly the specified weight/vector pairs. -/
theorem write_marked_channel
    (μ : X → ℝ) (p : Y → ℝ) (R : Y → X → ℝ)
    (hμ : ∀ x, 0 < μ x) (hR : ValidColumns R) (ha : Admissible μ R p) :
    Stochastic (Channel μ p R) ∧
    (∀ y, ∑ x, μ x * Channel μ p R x y = p y) ∧ BayesColumns (Channel μ p R) μ p = R := by
  have hb (x : X) (y : Y) : μ x * Channel μ p R x y = p y * R y x := by
    unfold Channel
    rw [mul_comm (μ x), div_mul_cancel₀ _ (ne_of_gt (hμ x))]
  refine ⟨⟨fun x y => div_nonneg (mul_nonneg (ha.1 y).le (hR.1 y x)) (hμ x).le, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [Channel]
    rw [← Finset.sum_div, ha.2.2, div_self (ne_of_gt (hμ x))]
  · intro y
    simp_rw [hb, ← Finset.mul_sum, hR.2, mul_one]
  · funext y x
    unfold BayesColumns
    rw [hb, mul_comm (p y), mul_div_cancel_right₀ _ (ne_of_gt (ha.1 y))]

/-- Coordinate null relations are exactly the standard affine-independence
condition, not ordinary linear independence of the column vectors. -/
theorem affine_iff_mathlib (R : Y → X → ℝ) :
    AffineIndependentColumns R ↔ AffineIndependent ℝ R := by
  rw [affineIndependent_iff_of_fintype ℝ R]
  have hcoord (d : Y → ℝ) (h0 : ∑ y, d y = 0) :
      (Finset.univ.weightedVSub R d = (0 : X → ℝ)) ↔
      ∀ x, ∑ y, d y * R y x = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination _ h0]
    constructor
    · intro h x
      simpa [Finset.sum_apply] using congrFun h x
    · intro h
      funext x
      simpa [Finset.sum_apply] using h x
  constructor
  · intro hi d h0 hv y
    exact congrFun (hi d ⟨h0, (hcoord d h0).mp hv⟩) y
  · intro hi d hd
    funext y
    exact hi d hd.1 ((hcoord d hd.1).mpr hd.2) y

/-- Affine independence gives uniqueness, including when a proposed second
positive solution is supplied as a different witness. -/
theorem affine_unique {μ : X → ℝ} {R : Y → X → ℝ} {p q : Y → ℝ}
    (hi : AffineIndependentColumns R) (hp : Admissible μ R p) (hq : Admissible μ R q) : p = q := by
  have h := hi (fun y => p y - q y) (by
    constructor
    · rw [Finset.sum_sub_distrib, hp.2.1, hq.2.1, sub_self]
    · intro x
      simp_rw [sub_mul, Finset.sum_sub_distrib, hp.2.2, hq.2.2, sub_self])
  funext y
  exact sub_eq_zero.mp (congrFun h y)

/-- Along every null direction, an entire open interval remains admissible
from a strictly positive starting point. A single radius works in every
coordinate; nonzero displacement along a nonzero direction really changes
the weights. -/
theorem positive_null_neighborhood {μ : X → ℝ} {R : Y → X → ℝ} {p d : Y → ℝ}
    (hp : Admissible μ R p) (hd : Direction R d) (hnd : d ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      Admissible μ R (fun y => p y + t * d y) ∧
      (t ≠ 0 → (fun y => p y + t * d y) ≠ p) := by
  let B : ℝ := 1 + ∑ y, |d y| / p y
  have hn (y : Y) : 0 ≤ |d y| / p y := div_nonneg (abs_nonneg _) (hp.1 y).le
  have hB : 0 < B := by
    have h := Finset.sum_nonneg (fun y (_ : y ∈ Finset.univ) => hn y)
    dsimp [B]
    linarith
  refine ⟨1 / B, div_pos zero_lt_one hB, ?_⟩
  intro t ht
  have htB := (lt_div_iff hB).mp ht
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro y
    have hbound0 : |d y| / p y ≤ ∑ j, |d j| / p j :=
      Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ y)
    have hbound1 : |d y| / p y ≤ B := by dsimp [B]; linarith
    have hbound2 : |d y| ≤ B * p y := (div_le_iff (hp.1 y)).mp hbound1
    have hm1 := mul_le_mul_of_nonneg_left hbound2 (abs_nonneg t)
    have hm2 := mul_lt_mul_of_pos_right htB (hp.1 y)
    rw [one_mul] at hm2
    have habs : |t * d y| < p y := by
      rw [abs_mul]
      calc
        _ ≤ |t| * (B * p y) := hm1
        _ = (|t| * B) * p y := (mul_assoc _ _ _).symm
        _ < p y := hm2
    have hneg := (abs_lt.mp habs).1
    change 0 < p y + t * d y
    linarith
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2.1, hd.1, mul_zero, add_zero]
  · intro x
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      hp.2.2, hd.2, mul_zero, add_zero]
  · intro hnt hEq
    apply hnd
    funext y
    have he := congrFun hEq y
    have hen : t * d y = 0 := by linarith
    exact (mul_eq_zero.mp hen).resolve_left hnt

/-- If affine independence fails, every strictly positive solution is
nonunique. This uses a nonzero direction, not merely one special example. -/
theorem affine_dependent_not_unique {μ : X → ℝ} {R : Y → X → ℝ} {p : Y → ℝ}
    (h : ¬ AffineIndependentColumns R) (hp : Admissible μ R p) :
    ∃ q : Y → ℝ, Admissible μ R q ∧ q ≠ p := by
  classical
  unfold AffineIndependentColumns at h
  push_neg at h
  obtain ⟨d, hd, hn⟩ := h
  obtain ⟨ε, hε, hnear⟩ := positive_null_neighborhood hp hd hn
  have ht : 0 < ε / 2 := by linarith
  have hsmall : |ε / 2| < ε := by rw [abs_of_pos ht]; linarith
  have res := hnear (ε / 2) hsmall
  exact ⟨_, res.1, res.2 (ne_of_gt ht)⟩

def ClassWeight (R : Y → X → ℝ) (p : Y → ℝ) (r : X → ℝ) : ℝ := by
  classical exact ∑ y, if R y = r then p y else 0

/-- Moving mass between different labels with the same vector leaves every
class aggregate unchanged. The certified displacement need not vanish. -/
theorem equal_column_split {μ : X → ℝ} {R : Y → X → ℝ} {p : Y → ℝ}
    (hp : Admissible μ R p) {a b : Y} (hab : a ≠ b) (hR : R a = R b) :
    ∃ q : Y → ℝ, Admissible μ R q ∧ q ≠ p ∧
      ∀ r, ClassWeight R q r = ClassWeight R p r := by
  classical
  let d : Y → ℝ := fun y => (if y = a then 1 else 0) - (if y = b then 1 else 0)
  have hd : Direction R d := by
    constructor
    · simp [d, Finset.sum_sub_distrib]
    · intro x
      simp [d, sub_mul, ite_mul, Finset.sum_sub_distrib, hR]
  have hn : d ≠ 0 := by
    intro hh
    have he := congrFun hh a
    norm_num [d, hab] at he
  obtain ⟨ε, hε, hnbr⟩ := positive_null_neighborhood hp hd hn
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have hsmall : |t| < ε := by rw [abs_of_pos ht]; dsimp [t]; linarith
  obtain ⟨hs, hdiff⟩ := hnbr t hsmall
  refine ⟨_, hs, hdiff (ne_of_gt ht), ?_⟩
  intro r
  let χ : Y → ℝ := fun y => if R y = r then 1 else 0
  have hc (w : Y → ℝ) :
      ClassWeight R w r = ∑ y, w y * χ y := by
    unfold ClassWeight
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : R y = r <;> simp [χ, h]
  have hχ : χ a = χ b := by simp [χ, hR]
  have hz : (∑ y, d y * χ y) = 0 := by
    simp [d, sub_mul, ite_mul, Finset.sum_sub_distrib, hχ]
  rw [hc, hc]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hz, mul_zero, add_zero]

/-- A stationary binary observation model with any specified flip rate. -/
def binaryStep (q : ℝ) (a b : Bool) : ℝ := if a = b then 1-q else q

def twoObservations (q : ℝ) (_x a b : Bool) : ℝ := (1/4) * binaryStep q a b

/-- Two different transition laws have exactly the same one-observation
joint table (and thus the same positive output weights and posteriors).
Each extends the same uniform stationary binary marginal. -/
theorem same_static_different_transition :
    let q := (1/4 : ℝ)
    let r := (3/4 : ℝ)
    (∀ x a, (∑ b, twoObservations q x a b) = 1/4 ∧
           (∑ b, twoObservations r x a b) = 1/4) ∧
    (∀ x b, (∑ a, twoObservations q x a b) = 1/4 ∧
           (∑ a, twoObservations r x a b) = 1/4) ∧
    (∀ x a b, 0 < twoObservations q x a b ∧ 0 < twoObservations r x a b) ∧
    twoObservations q false false true / (∑ b, twoObservations q false false b) = 1/4 ∧
    twoObservations r false false true / (∑ b, twoObservations r false false b) = 3/4 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x a; cases a <;> norm_num [twoObservations, binaryStep, Fintype.sum_bool]
  · intro x b; cases b <;> norm_num [twoObservations, binaryStep, Fintype.sum_bool]
  · intro x a b; cases a <;> cases b <;> norm_num [twoObservations, binaryStep]
  · norm_num [twoObservations, binaryStep, Fintype.sum_bool]
  · norm_num [twoObservations, binaryStep, Fintype.sum_bool]


end
end GSD37.MarkedBayes
