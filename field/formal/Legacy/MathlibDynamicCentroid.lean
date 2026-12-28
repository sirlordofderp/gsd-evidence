import MathlibWeightedCentroid
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace UCFH.Wave74

open UCFH.Wave72

universe u v
variable {J : Type u} {X : Type v} [Fintype J] [Fintype X]

def poolWeight (p : J → X → ℚ) (jx : J × X) : ℚ := p jx.1 jx.2

def poolTarget (y : J → X → ℚ) (jx : J × X) : ℚ := y jx.1 jx.2

theorem pooled_risk_is_layer_sum (p y : J → X → ℚ) (r : ℚ) :
    sqRisk (poolWeight p) (poolTarget y) r =
      ∑ j : J, sqRisk (p j) (y j) r := by
  unfold sqRisk poolWeight poolTarget
  exact Fintype.sum_prod_type

theorem pooled_decoder_minimizes_layer_sum (p y : J → X → ℚ)
    (hp : 0 < weightSum (poolWeight p)) (r : ℚ) :
    (∑ j : J, sqRisk (p j) (y j) (centroid (poolWeight p) (poolTarget y))) ≤
      ∑ j : J, sqRisk (p j) (y j) r := by
  rw [← pooled_risk_is_layer_sum, ← pooled_risk_is_layer_sum]
  exact centroid_minimizes _ _ hp r

theorem indexed_decoders_minimize_layer_sum (p y : J → X → ℚ)
    (hp : ∀ j, 0 < weightSum (p j)) (r : J → ℚ) :
    (∑ j : J, sqRisk (p j) (y j) (centroid (p j) (y j))) ≤
      ∑ j : J, sqRisk (p j) (y j) (r j) :=
  Finset.sum_le_sum (fun j _ => centroid_minimizes _ _ (hp j) (r j))

theorem extra_loss_without_index (p y : J → X → ℚ)
    (hp : ∀ j, weightSum (p j) ≠ 0) (r : ℚ) :
    sqRisk (poolWeight p) (poolTarget y) r =
      (∑ j : J, sqRisk (p j) (y j) (centroid (p j) (y j))) +
       ∑ j : J, weightSum (p j) * (r - centroid (p j) (y j))^2 := by
  rw [pooled_risk_is_layer_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl
    (fun j _ => weighted_variance_decomposition (p j) (y j) (hp j) r)

#print axioms pooled_decoder_minimizes_layer_sum
#print axioms indexed_decoders_minimize_layer_sum
#print axioms extra_loss_without_index

end UCFH.Wave74
