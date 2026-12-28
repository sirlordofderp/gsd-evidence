import GridWord

namespace Review.Grid
noncomputable section
variable {I : Type} [Fintype I]
def dy (j : ℕ) : ℝ := (1/2:ℝ)^j

def grow (m : ℕ) (u v : I → ℕ) : I ⊕ (Fin m × I) → ℕ
  | .inl i => u i
  | .inr z => v z.2 + 1

lemma grow_sum (m : ℕ) (u v : I → ℕ) :
    (∑ i, (grow m u v i : ℝ)) = (∑ i, (u i : ℝ)) +
      m * ((∑ i, (v i : ℝ)) + Fintype.card I) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [grow,Finset.sum_add_distrib]
  ring

lemma grow_moment (m k : ℕ) (u v : I → ℕ) :
    (∑ i, dy (grow m u v i)^k) = (∑ i, dy (u i)^k) +
      (m * (1/2:ℝ)^k) * (∑ i, dy (v i)^k) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have a (j : ℕ) : dy (j+1)^k = dy j ^ k * (1/2:ℝ)^k := by
    rw [dy,dy,pow_succ,mul_pow]
  simp [grow,a,← Finset.sum_mul]
  ring

def matched (H : ℕ) (u v : I → ℕ) : Prop :=
  (∃ i, u i = 0) ∧ (∀ i, 0 < v i) ∧
  (∑ i, (u i : ℝ)) = (∑ i, (v i : ℝ)) ∧ agree (dy ∘ u) (dy ∘ v) H

theorem extend {H : ℕ} (u v : I → ℕ) (h : matched H u v) :
    matched (H+1) (grow (2^(H+1)) u v) (grow (2^(H+1)) v u) := by
  obtain ⟨⟨i,hi⟩,hv,s,a⟩ := h
  refine ⟨⟨Sum.inl i,hi⟩,?_,?_,?_⟩
  · rintro (j|z)
    · exact hv j
    · exact Nat.succ_pos _
  · rw [grow_sum,grow_sum,s]
  intro k hk
  simp only [Function.comp_apply,grow_moment]
  rcases Nat.eq_or_lt_of_le hk with e | l
  · subst k
    push_cast
    rw [← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul,one_mul,add_comm]
  · have h0 := a k (by omega)
    simp only [Function.comp_apply] at h0
    rw [h0]

theorem exists_pair (H : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (u v : J → ℕ), matched H u v := by
  induction H with
  | zero =>
    refine ⟨Bool, inferInstance, fun i => if i then 0 else 2,fun _ => 1,
      ⟨true,rfl⟩, fun _ => Nat.zero_lt_one, ?_, ?_⟩
    · norm_num
    · intro k hk
      have e : k = 0 := by omega
      simp [e]
  | succ H ih =>
    obtain ⟨J,f,u,v,h⟩ := ih
    letI : Fintype J := f
    exact ⟨_,inferInstance,_,_,extend u v h⟩

theorem log_equal {H : ℕ} (u v : I → ℕ) (h : matched H u v) :
    (∑ i, Real.log (dy (u i))) = ∑ i, Real.log (dy (v i)) := by
  simp only [dy,Real.log_pow,← Finset.sum_mul,h.2.2.1]

-- Sum over slots, before division by the common cardinality.
def area (u : I → ℕ) (d b : ℝ) := ∑ i, 1 / (d + b * u i)

theorem arbitrarily_far {H : ℕ} (u v : I → ℕ) (h : matched H u v)
    (b c a : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (ha : 0 ≤ a) :
    ∃ d : ℝ, 0 < d ∧ c * area v d b + a < area u d b := by
  obtain ⟨j,hj⟩ := h.1
  let K : ℝ := Fintype.card I * (1 / b)
  have _kp : 0 ≤ K := by dsimp [K]; positivity
  let d := 1 / (c*K+a+1)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,hd,separated _ _ d 1 K hd ?_ ?_ c a hc ?_⟩
  · have l : 1 / (d+b*u j) ≤ area u d b :=
      Finset.single_le_sum (f := fun i => 1 / (d+b*u i))
        (fun i _ => by positivity) (Finset.mem_univ j)
    simpa [hj] using l
  · calc
      _ ≤ ∑ _ : I, 1 / b := by
        apply Finset.sum_le_sum
        intro i _
        have hv : (1:ℝ) ≤ v i := by exact_mod_cast h.2.1 i
        exact one_div_le_one_div_of_le hb (by nlinarith)
      _ = K := by simp [K]
  · have e : d * (c*K+a+1) = 1 := by
      dsimp only [d]
      exact one_div_mul_cancel (by positivity)
    linarith

#print axioms arbitrarily_far
#print axioms extend
#print axioms exists_pair
#print axioms log_equal
end
end Review.Grid
