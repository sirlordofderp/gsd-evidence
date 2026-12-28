import Mathlib.Tactic

namespace GSD.B06.Dyadic

/-- A representation by an integer count on a padded uniform binary tape. -/
def SlotRep (p : ℚ) (bits : ℕ) : Prop := ∃ z : ℤ, p = (z : ℚ) / (2:ℚ)^bits

theorem odd_slots_min (q : ℤ) (k : ℕ) (hq : Odd q) :
    ∀ L, SlotRep ((q:ℚ)/(2:ℚ)^k) L → k ≤ L := by
  intro L h
  obtain ⟨z,h⟩ := h
  by_contra hh
  obtain ⟨d,hd⟩ : ∃ d, k = L + d + 1 := ⟨k-L-1, by omega⟩
  rw [hd,pow_succ,pow_add] at h
  have h2 : (2:ℚ)^L ≠ 0 := by positivity
  field_simp at h
  have hz : (q:ℚ) = 2 * ((2:ℚ)^d * (z:ℚ)) := by
    apply mul_right_cancel₀ h2
    linarith only [h]
  have heq : q = 2 * ((2:ℤ)^d * z) := by exact_mod_cast hz
  obtain ⟨a,ha⟩ := hq
  omega

/-- Binary parity probability under independent flips, characterized by its
one-step update rather than mistaking a terminal marginal for a whole path. -/
def endProb (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => p*(1 - endProb p n) + (1-p)*endProb p n

theorem parity_formula (p : ℚ) (t : ℕ) :
    endProb p t = (1 - (1-2*p)^t) / 2 := by
  induction t with
  | zero => simp [endProb]
  | succ t ih => rw [endProb,ih,pow_succ]; ring

/-- One event (a repeated increment) already requires bT slots in exponent. -/
theorem path_budget (m : ℤ) (b T : ℕ) (hm : Odd m) :
    let p := ((m:ℚ)/(2:ℚ)^b)^T
    SlotRep p (b*T) ∧ ∀ L, SlotRep p L → b*T ≤ L := by
  dsimp only
  rw [div_pow, ← pow_mul]
  have hcast : ((m^T:ℤ):ℚ) = (m:ℚ)^T := by norm_cast
  refine ⟨⟨m^T, by rw [hcast]⟩,?_⟩
  rw [← hcast]
  exact odd_slots_min (m^T) (b*T) hm.pow

/-- b=s+1≥2, T>0. Exact terminal denominator exponent s*T+1. -/
theorem endpoint_budget (m : ℤ) (s T : ℕ) (hm : Odd m) (hs : 0 < s) (ht : 0 < T) :
    let p := endProb ((m:ℚ)/(2:ℚ)^(s+1)) T
    SlotRep p (s*T+1) ∧ ∀ L, SlotRep p L → s*T+1 ≤ L := by
  dsimp only
  let u : ℤ := 2^s - m
  let a : ℤ := 2^(s*T)-u^T
  have evenTwo : Even (2:ℤ) := ⟨1,by decide⟩
  have hu : Odd u := (evenTwo.pow_of_ne_zero hs.ne').sub_odd hm
  have ha : Odd a := (evenTwo.pow_of_ne_zero (Nat.mul_pos hs ht).ne').sub_odd hu.pow
  have hx : 1 - 2*((m:ℚ)/(2:ℚ)^(s+1)) = (u:ℚ)/(2:ℚ)^s := by
    simp only [u,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,pow_succ]
    field_simp; ring
  have heq : endProb ((m:ℚ)/(2:ℚ)^(s+1)) T = (a:ℚ)/(2:ℚ)^(s*T+1) := by
    rw [parity_formula,hx,div_pow, ←pow_mul]
    simp only [a,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,pow_succ]
    field_simp
  rw [heq]
  exact ⟨⟨a,rfl⟩,odd_slots_min a (s*T+1) ha⟩

theorem fair_endpoint (T : ℕ) (ht : T ≠ 0) :
    endProb (1/2) T = 1/2 := by rw [parity_formula]; norm_num [zero_pow ht]

#print axioms odd_slots_min
#print axioms parity_formula
#print axioms path_budget
#print axioms endpoint_budget
#print axioms fair_endpoint
end GSD.B06.Dyadic
