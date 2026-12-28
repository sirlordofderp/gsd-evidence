import MathlibBiasedRobust
import MathlibANFDistance
import MathlibRobustLinear

namespace UCFH.MembershipRobust
open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFDistance UCFH.BiasedRobust

instance cubeFinite : (n : ℕ) → Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI : Fintype (Cube n) := cubeFinite n
    exact inferInstanceAs (Fintype (Bool × Cube n))

theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change @Fintype.card (Bool × Cube n) _ = 2^(n+1)
    rw [Fintype.card_prod, ih, Fintype.card_bool, pow_succ, Nat.mul_comm]

def splitSupport (n : ℕ) (f : Cube (n+1) → ZMod 2) :
    {x : Cube (n+1) // f x = 1} ≃
      ({x : Cube n // f (false,x) = 1} ⊕ {x : Cube n // f (true,x) = 1}) where
  toFun := fun x =>
    match x with
    | ⟨(false,y),h⟩ => Sum.inl ⟨y,h⟩
    | ⟨(true,y),h⟩ => Sum.inr ⟨y,h⟩
  invFun := fun x =>
    match x with
    | Sum.inl ⟨y,h⟩ => ⟨(false,y),h⟩
    | Sum.inr ⟨y,h⟩ => ⟨(true,y),h⟩
  left_inv := by rintro ⟨⟨b,x⟩,h⟩; cases b <;> rfl
  right_inv := by rintro (x|x) <;> cases x <;> rfl

theorem support_card (n : ℕ) (f : Cube n → ZMod 2) :
    Fintype.card {x : Cube n // f x = 1} = ReedMuller.weight n (chart n f) := by
  induction n with
  | zero =>
    rw [Fintype.card_subtype]
    by_cases h : f () = 1
    · simp [chart, ReedMuller.weight, h, Cube]
      rw [Finset.filter_true_of_mem (by simp)]
      simp
    · simp [chart, ReedMuller.weight, h, Cube]
      apply Finset.filter_false_of_mem
      simp
  | succ n ih =>
    rw [Fintype.card_congr (splitSupport n f), Fintype.card_sum, ih, ih]
    rfl

variable {T I : Type*}

theorem robust_actual_memberships (tests : Finset T) (n d k need : ℕ) (hd : d ≤ n)
    (forms : T → Cube n → ZMod 2)
    (degree : ∀ t ∈ tests, DegreeBound n d (compile n (forms t)))
    (nonzero : ∀ t ∈ tests, ∃ x, forms t x ≠ 0)
    (budget : tests.card * bad (2^n) (2^(n-d)) k need < (2^n)^k) :
    ∃ probes : List (Cube n), probes.length = k ∧
      ∀ t ∈ tests, need ≤ (probes.filter fun x => decide (forms t x = 1)).length := by
  have hc : (Finset.univ : Finset (Cube n)).card = 2^n := by rw [Finset.card_univ, cube_card]
  have hits : ∀ t ∈ tests, 2^(n-d) ≤
      ((Finset.univ : Finset (Cube n)).filter fun x => forms t x = 1).card := by
    intro t ht
    rw [← Fintype.card_subtype, support_card]
    exact ReedMuller.absolute_distance n d (chart n (forms t)) hd
      (ANF_to_bounded n d (forms t) (degree t ht)) ((positive_iff n _).mpr (nonzero t ht))
  have hb := budget
  rw [← hc] at hb
  obtain ⟨p,hp,_,hh⟩ := robust_biased_hit_count (fun x t => forms t x = 1)
    Finset.univ tests (2^(n-d)) k need hits hb
  exact ⟨p,hp,hh⟩

theorem membership_pair_distance (tests : Finset T) (n d k e : ℕ) (hd : d ≤ n)
    (forms : T → Cube n → ZMod 2) (hyp : I → Cube n → ZMod 2)
    (degree : ∀ t ∈ tests, DegreeBound n d (compile n (forms t)))
    (nonzero : ∀ t ∈ tests, ∃ x, forms t x ≠ 0)
    (cover : ∀ i j, i ≠ j → ∃ t ∈ tests, ∀ x, forms t x = hyp i x - hyp j x)
    (budget : tests.card * bad (2^n) (2^(n-d)) k (2*e+1) < (2^n)^k) :
    ∃ p : List (Cube n), p.length = k ∧ ∀ i j, i ≠ j →
      2*e+1 ≤ (p.filter fun x => decide (hyp i x ≠ hyp j x)).length := by
  obtain ⟨p,hp,h⟩ := robust_actual_memberships tests n d k (2*e+1) hd forms degree nonzero budget
  refine ⟨p,hp,?_⟩
  intro i j hij
  obtain ⟨t,ht,he⟩ := cover i j hij
  have hc := h t ht
  have hpred : (fun x => decide (forms t x = 1)) =
      (fun x => decide (hyp i x ≠ hyp j x)) := by
    funext x
    rw [he x]
    exact Bool.decide_congr (UCFH.RobustLinear.bit_sub_one_iff_ne (hyp i x) (hyp j x))
  rw [hpred] at hc
  exact hc

#print axioms cube_card
#print axioms support_card
#print axioms robust_actual_memberships
#print axioms membership_pair_distance

end UCFH.MembershipRobust
