import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Review.Grid
noncomputable section
variable {I : Type} [Fintype I]
-- For consecutive observed spins the signed edge mark is their product.
-- A block between refreshes has a single latent spin-correlation parameter.
def likelihood (x : ℝ) : List ℝ → ℝ
  | [] => 1
  | a :: w => (1 + a*x)/2 * likelihood x w

def agree (x y : I → ℝ) (H : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ H → (∑ i, x i ^ k) = ∑ i, y i ^ k

theorem common_scale (x y : I → ℝ) (H : ℕ) (h : agree x y H) (r : ℝ) :
    agree (fun i => r*x i) (fun i => r*y i) H := by
  intro k hk
  simp only [mul_pow, ← Finset.mul_sum,h k hk]

theorem common_log (x y : I → ℝ) (h : (∑ i, Real.log (x i)) = ∑ i, Real.log (y i))
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (r : ℝ) (hr : 0 < r) :
    (∑ i, Real.log (r*x i)) = ∑ i, Real.log (r*y i) := by
  simp only [Real.log_mul hr.ne' (hx _).ne', Real.log_mul hr.ne' (hy _).ne',
    Finset.sum_add_distrib,h]

theorem block (x y : I → ℝ) (H : ℕ) (h : agree x y H)
    (w : List ℝ) (k : ℕ) (hk : k+w.length ≤ H) :
    (∑ i, x i ^ k * likelihood (x i) w) =
    ∑ i, y i ^ k * likelihood (y i) w := by
  induction w generalizing k with
  | nil => simpa [likelihood] using h k hk
  | cons a w ih =>
    have split (z : ℝ) :
        z^k * likelihood z (a::w) = (z^k * likelihood z w)/2 +
          a/2 * (z^(k+1) * likelihood z w) := by
      rw [likelihood,pow_succ]; ring
    simp only [List.length_cons] at hk
    simp only [split,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
      ih k (by omega),ih (k+1) (by omega)]

-- One fair initial spin per block, uniform latent slot.
def segment (x : I → ℝ) (w : List ℝ) : ℝ :=
  (∑ i, likelihood (x i) w) / (2 * Fintype.card I)

theorem schedule (x y : I → ℝ) (H : ℕ) (h : agree x y H)
    (blocks : List (List ℝ)) (bound : ∀ w ∈ blocks, w.length ≤ H) :
    (blocks.map (segment x)).prod = (blocks.map (segment y)).prod := by
  have e : ∀ w ∈ blocks, segment x w = segment y w := by
    intro w hw
    have q := block x y H h w 0 (by simpa using bound w hw)
    simp only [pow_zero,one_mul] at q
    unfold segment
    rw [q]
  clear bound
  induction blocks with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,e w (by simp),
      ih (fun t ht => e t (List.mem_cons_of_mem w ht))]

theorem full_word {S : Type} [Fintype S] (x y : I → ℝ) (H : ℕ)
    (h : agree x y H) (law : S → ℝ) (pieces : S → List (List ℝ))
    (bound : ∀ s, ∀ w ∈ pieces s, w.length ≤ H) :
    (∑ s, law s * ((pieces s).map (segment x)).prod) =
    ∑ s, law s * ((pieces s).map (segment y)).prod := by
  apply Finset.sum_congr rfl
  intro s _
  rw [schedule x y H h _ (bound s)]

theorem separated (L U d p K : ℝ) (hd : 0 < d) (lower : p/d ≤ L)
    (upper : U ≤ K) (c a : ℝ) (hc : 0 ≤ c) (small : d*(c*K+a) < p) :
    c*U+a < L := by
  have h : c*K + a < p/d := (lt_div_iff hd).mpr (by rwa [mul_comm])
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left upper hc) a) (h.trans_le lower)
#print axioms common_scale
#print axioms common_log
#print axioms block
#print axioms schedule
#print axioms full_word
#print axioms separated
end
end Review.Grid
