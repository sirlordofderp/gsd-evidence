import MathlibANF
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace UCFH.ReedMuller

def Table : ℕ → Type
  | 0 => Bool
  | n+1 => Table n × Table n

def weight : (n : ℕ) → Table n → ℕ
  | 0, false => 0
  | 0, true => 1
  | n+1, (a,b) => weight n a + weight n b

def diff : (n : ℕ) → Table n → Table n → Table n
  | 0, a, b => xor a b
  | n+1, (a,b), (c,d) => (diff n a c, diff n b d)

def Bounded : (n : ℕ) → ℕ → Table n → Prop
  | 0, _, _ => True
  | n+1, 0, (a,b) => Bounded n 0 a ∧ a = b
  | n+1, d+1, (a,b) => Bounded n (d+1) a ∧ Bounded n d (diff n a b)

theorem diff_weight_le (n : ℕ) (a b : Table n) :
    weight n (diff n a b) ≤ weight n a + weight n b := by
  induction n with
  | zero => cases a <;> cases b <;> simp [diff, weight]
  | succ n ih =>
    rcases a with ⟨a₀,a₁⟩
    rcases b with ⟨b₀,b₁⟩
    have h₀ := ih a₀ b₀
    have h₁ := ih a₁ b₁
    simp only [weight, diff]
    omega

theorem diff_weight_zero (n : ℕ) (a b : Table n)
    (h : weight n (diff n a b) = 0) : a = b := by
  induction n with
  | zero => cases a <;> cases b <;> simp_all [diff, weight]
  | succ n ih =>
    rcases a with ⟨a₀,a₁⟩
    rcases b with ⟨b₀,b₁⟩
    simp only [diff, weight] at h
    have h₀ : weight n (diff n a₀ b₀) = 0 := by omega
    have h₁ : weight n (diff n a₁ b₁) = 0 := by omega
    rw [ih _ _ h₀, ih _ _ h₁]

theorem relative_distance (n d : ℕ) (a : Table n)
    (hd : Bounded n d a) (hn : 0 < weight n a) :
    2^n ≤ 2^d * weight n a := by
  induction n generalizing d with
  | zero =>
    simpa using Nat.mul_le_mul (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) d))
      (Nat.succ_le_of_lt hn)
  | succ n ih =>
    rcases a with ⟨a,b⟩
    cases d with
    | zero =>
      change Bounded n 0 a ∧ a = b at hd
      obtain ⟨ha, rfl⟩ := hd
      change 0 < weight n a + weight n a at hn
      have hw : 0 < weight n a := by omega
      have hh := ih 0 a ha hw
      simp only [weight, pow_zero, one_mul, pow_succ] at hh ⊢
      omega
    | succ d =>
      change Bounded n (d+1) a ∧ Bounded n d (diff n a b) at hd
      obtain ⟨ha,hdelta⟩ := hd
      change 0 < weight n a + weight n b at hn
      change 2^(n+1) ≤ 2^(d+1) * (weight n a + weight n b)
      by_cases hz : weight n (diff n a b) = 0
      · obtain rfl := diff_weight_zero n a b hz
        have hw : 0 < weight n a := by omega
        have hh := ih (d+1) a ha hw
        have hdouble := Nat.mul_le_mul_right 2 hh
        simpa [pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
          ← two_mul] using hdouble
      · have hp : 0 < weight n (diff n a b) := Nat.pos_of_ne_zero hz
        have h₀ := ih d (diff n a b) hdelta hp
        have h₁ := Nat.mul_le_mul_left (2^d) (diff_weight_le n a b)
        have h₂ := Nat.mul_le_mul_right 2 (h₀.trans h₁)
        simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h₂

theorem absolute_distance (n d : ℕ) (a : Table n) (hle : d ≤ n)
    (hd : Bounded n d a) (hn : 0 < weight n a) : 2^(n-d) ≤ weight n a := by
  have h := relative_distance n d a hd hn
  have hpow : (2:ℕ)^n = 2^d * 2^(n-d) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow] at h
  exact le_of_not_gt (fun hbad =>
    (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left hbad (pow_pos (by decide) _)))

#print axioms diff_weight_le
#print axioms diff_weight_zero
#print axioms relative_distance
#print axioms absolute_distance

end UCFH.ReedMuller
