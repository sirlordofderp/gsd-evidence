import MathlibConditionalChoice

open scoped BigOperators

namespace UCFH.RobustCounting
open UCFH.ConditionalChoice

-- A transcript is bad when it supplies fewer than d additional hits.
def tail : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 0 else 1
  | r+1, d => tail r d + tail r (d-1)

theorem scale_sum {A : Type*} (s : Finset A) (a : ℕ) (f : A → ℕ) :
    a * (∑ x ∈ s, f x) = ∑ x ∈ s, a * f x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro x rest hx ih
    simp [Finset.sum_insert, hx, Nat.mul_add, ih]

variable {C T : Type*}
variable (good : C → T → Prop) [∀ c t, Decidable (good c t)]

theorem filter_constant (choices : Finset C) (P : C → Prop) [DecidablePred P] (a : ℕ) :
    (∑ c ∈ choices, if P c then a else 0) = (choices.filter P).card * a := by
  rw [← Finset.sum_filter]
  simp

theorem tail_sum_one (choices : Finset C) (q r d : ℕ) (t : T)
    (hit : (choices.filter fun c => good c t).card = q)
    (miss : (choices.filter fun c => ¬ good c t).card = q) :
    (∑ c ∈ choices, tail r (if good c t then d-1 else d)) = q * tail (r+1) d := by
  have h : (∑ c ∈ choices, tail r (if good c t then d-1 else d)) =
      ∑ c ∈ choices, ((if good c t then tail r (d-1) else 0) +
        (if ¬ good c t then tail r d else 0)) := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases z : good c t <;> simp [z]
  rw [h, Finset.sum_add_distrib, filter_constant, filter_constant, hit, miss]
  simp only [tail, Nat.mul_add, Nat.add_comm]

def step (d : T → ℕ) (c : C) : T → ℕ :=
  fun t => if good c t then d t - 1 else d t

def potential (tests : Finset T) (q r : ℕ) (d : T → ℕ) : ℕ :=
  q^r * ∑ t ∈ tests, tail r (d t)

theorem branch_count (choices : Finset C) (tests : Finset T) (q r : ℕ) (d : T → ℕ)
    (hit : ∀ t ∈ tests, (choices.filter fun c => good c t).card = q)
    (miss : ∀ t ∈ tests, (choices.filter fun c => ¬ good c t).card = q) :
    (∑ c ∈ choices, potential tests q r (step good d c)) = potential tests q (r+1) d := by
  unfold potential step
  rw [← scale_sum, Finset.sum_comm]
  have h : (∑ t ∈ tests, ∑ c ∈ choices, tail r (if good c t then d t - 1 else d t)) =
      ∑ t ∈ tests, q * tail (r+1) (d t) := by
    apply Finset.sum_congr rfl
    intro t ht
    exact tail_sum_one good choices q r (d t) t (hit t ht) (miss t ht)
  rw [h, ← scale_sum, ← Nat.mul_assoc, ← pow_succ]

theorem robust_zero_deficits (choices : Finset C) (tests : Finset T) (q k : ℕ)
    (d : T → ℕ)
    (hit : ∀ t ∈ tests, (choices.filter fun c => good c t).card = q)
    (miss : ∀ t ∈ tests, (choices.filter fun c => ¬ good c t).card = q)
    (budget : potential tests q k d < choices.card^k) :
    ∃ word : List C, word.length = k ∧ (∀ c ∈ word, c ∈ choices) ∧
      ∀ t ∈ tests, follow (step good) d word t = 0 := by
  obtain ⟨word, hlen, hlegal, hz⟩ :=
    eliminate_bad_count choices (step good) (potential tests q)
      (fun r diffs => le_of_eq (branch_count good choices tests q r diffs hit miss)) k d budget
  refine ⟨word, hlen, hlegal, ?_⟩
  intro t ht
  have hz' : (∑ a ∈ tests, tail 0 (follow (step good) d word a)) = 0 := by
    simpa [potential] using hz
  have hle : tail 0 (follow (step good) d word t) ≤
      ∑ a ∈ tests, tail 0 (follow (step good) d word a) :=
    Finset.single_le_sum (f := fun a => tail 0 (follow (step good) d word a))
      (fun _ _ => Nat.zero_le _) ht
  rw [hz'] at hle
  by_contra hbad
  simp [tail, hbad] at hle

theorem follow_deficit (d : T → ℕ) (word : List C) (t : T) :
    follow (step good) d word t = d t - (word.filter fun c => decide (good c t)).length := by
  induction word generalizing d with
  | nil => simp [follow]
  | cons c cs ih =>
    change follow (step good) (step good d c) cs t =
      d t - ((c :: cs).filter fun x => decide (good x t)).length
    rw [ih]
    by_cases h : good c t
    · simp [step, h, Nat.sub_sub, Nat.add_comm]
    · simp [step, h]

theorem robust_hit_count (choices : Finset C) (tests : Finset T) (q k need : ℕ)
    (hit : ∀ t ∈ tests, (choices.filter fun c => good c t).card = q)
    (miss : ∀ t ∈ tests, (choices.filter fun c => ¬ good c t).card = q)
    (budget : potential tests q k (fun _ => need) < choices.card^k) :
    ∃ word : List C, word.length = k ∧ (∀ c ∈ word, c ∈ choices) ∧
      ∀ t ∈ tests, need ≤ (word.filter fun c => decide (good c t)).length := by
  obtain ⟨word, hlen, hlegal, hd⟩ :=
    robust_zero_deficits good choices tests q k (fun _ => need) hit miss budget
  refine ⟨word, hlen, hlegal, ?_⟩
  intro t ht
  have hz := hd t ht
  rw [follow_deficit] at hz
  exact Nat.sub_eq_zero_iff_le.mp hz

#print axioms robust_hit_count
#print axioms tail_sum_one
#print axioms branch_count
#print axioms robust_zero_deficits
#print axioms follow_deficit

end UCFH.RobustCounting
