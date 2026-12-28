import Mathlib.Tactic

namespace GSD10.IntegerCaps

def caps (q r j : ℤ) :=
  q*r + q*j ≤ (q+1)*r ∧ 2*q*r-q*j ≤ (2*q-1)*r

theorem caps_iff (q r j : ℤ) : caps q r j ↔ q*j=r := by
  unfold caps
  constructor
  · rintro ⟨h,g⟩
    nlinarith
  · intro h
    constructor <;> nlinarith

theorem feasible_iff {q r : ℤ} (hq : 2 ≤ q) (hr : 0 ≤ r) :
    (∃ j : ℤ, 0 ≤ j ∧ j ≤ r ∧ caps q r j) ↔ q ∣ r := by
  constructor
  · rintro ⟨j,_,_,h⟩
    exact ⟨j, ((caps_iff _ _ _).1 h).symm⟩
  · rintro ⟨j,h⟩
    have h0 : 0 ≤ j := by
      by_contra! neg
      have := mul_neg_of_pos_of_neg (show 0<q by omega) neg
      omega
    exact ⟨j,h0,by nlinarith [mul_nonneg (show 0 ≤ q-1 by omega) h0],
      (caps_iff _ _ _).2 h.symm⟩

end GSD10.IntegerCaps
