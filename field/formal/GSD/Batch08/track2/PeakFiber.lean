import Mathlib.Order.MinMax

namespace GSD08.PeakFiber
variable {R H E : Type} [LinearOrder R]

/-- For each coordinate use the least earlier peak among histories reaching
the edge. This minimum must be attained, not merely be a numerical infimum. -/
theorem meter_fiber (p : H → R) (m c c' : R) (lb : ∀ h, m ≤ p h)
    (atMin : ∃ h, p h = m) :
    (∀ h, max (p h) c' = max (p h) c) ↔
      (if m < c then c' = c else c' ≤ m) := by
  obtain ⟨h,hh⟩ := atMin
  constructor
  · intro he
    have eq := he h
    rw [hh] at eq
    split
    next ht =>
      rw [max_eq_right ht.le] at eq
      by_cases ht' : m ≤ c'
      · simpa [max_eq_right ht'] using eq
      · rw [max_eq_left (le_of_not_ge ht')] at eq
        exact (ht.ne eq).elim
    next ht =>
      rw [max_eq_left (le_of_not_gt ht)] at eq
      exact eq ▸ le_max_right m c'
  · intro hc h
    split at hc
    next => rw [hc]
    next ht => rw [max_eq_left (hc.trans (lb h)),
                     max_eq_left ((le_of_not_gt ht).trans (lb h))]

/-- Independent edge/coordinate unknowns: Cartesian product, with no
off-diagonal joint constraint hidden in the observed before/after pairs. -/
theorem joint_product (History : E → Type) (p : (e : E) → History e → R)
    (m c alt : E → R) (lb : ∀ e h, m e ≤ p e h)
    (attained : ∀ e, ∃ h, p e h = m e) :
    (∀ e h, max (p e h) (alt e) = max (p e h) (c e)) ↔
      (∀ e, if m e < c e then alt e = c e else alt e ≤ m e) := by
  constructor
  · intro hh e; exact (meter_fiber (p e) (m e) (c e) (alt e) (lb e) (attained e)).1 (hh e)
  · intro hh e; exact (meter_fiber (p e) (m e) (c e) (alt e) (lb e) (attained e)).2 (hh e)
end GSD08.PeakFiber
