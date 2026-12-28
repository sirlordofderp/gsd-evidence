import Mathlib.Tactic

namespace GSD15.ChargeThreshold

/-- Necessary projection of all legal (2,k,k+2) pair exchanges onto site 3:
the first pair fixes z, the second changes it by an even integer;
a nontrivial third-pair move has projected displacement at least k. -/
def projected (k z w : ℕ) : Prop := z % 2 = w % 2 ∨ z+k ≤ w ∨ w+k ≤ z

/-- The assumed pair grammar permits a same-z step or a multiple of a
size-two or size-k step. Both signs and the zero step are covered. -/
theorem native_projects (k z w : ℕ)
    (step : z = w ∨ (∃ m, w = z + 2*m ∨ z = w + 2*m) ∨
                     (∃ m, w = z + k*m ∨ z = w + k*m)) : projected k z w := by
  unfold projected
  rcases step with h | ⟨m,h|h⟩ | ⟨m,h|h⟩
  · left; omega
  · left; omega
  · left; omega
  · cases m with
    | zero => simp_all
    | succ j => right; left; rw [h, Nat.mul_succ]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  · cases m with
    | zero => simp_all
    | succ j => right; right; rw [h, Nat.mul_succ]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _

inductive Walk (k T : ℕ) : ℕ → ℕ → Prop
  | refl (z) : Walk k T z z
  | push {z a b} (prior : Walk k T z a) (ha : (k+2)*a ≤ T)
      (hb : (k+2)*b ≤ T) (step : projected k a b) : Walk k T z b

theorem subthreshold_lt (k T z : ℕ) (hz : (k+2)*z ≤ T) (hT : T < k*(k+2)) :
    z < k := by
  by_contra! hc
  have h := Nat.mul_le_mul_left (k+2) hc
  nlinarith

theorem subthreshold_parity {k T z w : ℕ} (hT : T < k*(k+2))
    (path : Walk k T z w) : z % 2 = w % 2 := by
  induction path with
  | refl => rfl
  | push _ ha hb step ih =>
    have h1 := subthreshold_lt _ _ _ ha hT
    have h2 := subthreshold_lt _ _ _ hb hT
    rcases step with h|h|h <;> omega

theorem borrow_lower (k r charge : ℕ) (hk : 1 ≤ k)
    (path : Walk k (k+2+charge) r (r+1)) : (k-1)*(k+2) ≤ charge := by
  have ht : k*(k+2) ≤ k+2+charge := by
    by_contra! hc
    have h := subthreshold_parity hc path
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  nlinarith

end GSD15.ChargeThreshold
