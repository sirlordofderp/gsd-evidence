import Mathlib.Tactic

namespace GSD19.UniformReadCost

-- Signed arithmetic to express the source's subtracted term without clipped subtraction.
def cost (k : ℕ) : ℤ :=
  if k=0 then 0 else (k : ℤ) * ((Nat.log 2 k : ℤ)+2) - (2:ℤ)^(Nat.log 2 k+1)

theorem cost_first_step : cost 1 - cost 0 = 0 := by norm_num [cost]

theorem cost_increment {k : ℕ} (hk : 0 < k) :
    cost (k+1) - cost k = (Nat.log 2 k : ℤ)+2 := by
  let a := Nat.log 2 k
  have ha : 2^a ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hb : k < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) k
  simp only [cost, if_neg (Nat.succ_ne_zero k), if_neg (Nat.ne_of_gt hk)]
  by_cases edge : k+1 = 2^(a+1)
  · have hs : Nat.log 2 (k+1) = a+1 := by rw [edge, Nat.log_pow (by decide : 1<2)]
    have he : (k:ℤ)+1 = (2:ℤ)^(a+1) := by exact_mod_cast edge
    rw [hs]
    change (((k+1:ℕ):ℤ) * (((a+1:ℕ):ℤ)+2) - (2:ℤ)^(a+1+1)) -
      ((k:ℤ)*((a:ℤ)+2)-(2:ℤ)^(a+1)) = (a:ℤ)+2
    rw [pow_succ (2:ℤ) (a+1), ← he]
    push_cast
    ring
  · have hs : Nat.log 2 (k+1) = a := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
    rw [hs]
    change (((k+1:ℕ):ℤ) * ((a:ℤ)+2) - (2:ℤ)^(a+1)) -
      ((k:ℤ)*((a:ℤ)+2)-(2:ℤ)^(a+1)) = (a:ℤ)+2
    push_cast
    ring

-- Move one candidate from a cell of size b+1 to a cell of size a, when a≤b.
theorem balancing_exchange {a b : ℕ} (hab : a ≤ b) :
    cost (a+1) + cost b ≤ cost a + cost (b+1) := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b; omega
    · have s := cost_increment (Nat.pos_of_ne_zero hb)
      change cost 1 + cost b ≤ cost 0 + cost (b+1)
      have s₀ := cost_first_step
      have := Int.natCast_nonneg (Nat.log 2 b)
      omega
  · have sa := cost_increment (Nat.pos_of_ne_zero ha)
    have sb := cost_increment (lt_of_lt_of_le (Nat.pos_of_ne_zero ha) hab)
    have monot : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_monotone hab
    omega

end GSD19.UniformReadCost
