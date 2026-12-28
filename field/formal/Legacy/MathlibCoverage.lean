import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

open scoped BigOperators

namespace UCFH.Coverage
variable {X T : Type*}
variable (good : X → T → Prop) [∀ (x : X) (t : T), Decidable (good x t)]

def score (ts : Finset T) (x : X) : ℕ :=
  ∑ t ∈ ts, if good x t then 1 else 0

theorem indicator_card {A : Type*} (s : Finset A)
    (p : A → Prop) [DecidablePred p] :
    (∑ a ∈ s, if p a then (1 : ℕ) else 0) = (s.filter p).card := by
  rw [← Finset.sum_filter]
  simp

theorem double_count (xs : Finset X) (ts : Finset T) :
    (∑ x ∈ xs, score good ts x) =
      ∑ t ∈ ts, (xs.filter fun x => good x t).card := by
  unfold score
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun t _ => indicator_card xs (fun x => good x t))

theorem exists_half (xs : Finset X) (ts : Finset T) (hne : xs.Nonempty)
    (balanced : ∀ t ∈ ts, 2 * (xs.filter fun x => good x t).card = xs.card) :
    ∃ x ∈ xs, ts.card ≤ 2 * score good ts x := by
  have hd : (∑ x ∈ xs, 2 * score good ts x) = xs.card * ts.card := by
    calc
      _ = 2 * ∑ x ∈ xs, score good ts x := by simp only [two_mul, Finset.sum_add_distrib]
      _ = 2 * ∑ t ∈ ts, (xs.filter fun x => good x t).card := by
        rw [double_count]
      _ = ∑ t ∈ ts, 2 * (xs.filter fun x => good x t).card := by
        simp only [two_mul, Finset.sum_add_distrib]
      _ = ∑ _t ∈ ts, xs.card := Finset.sum_congr rfl balanced
      _ = xs.card * ts.card := by simp [Nat.mul_comm]
  by_contra bad
  have hs : ∀ x ∈ xs, 2 * score good ts x < ts.card := by
    intro x hx
    apply lt_of_not_ge
    intro hc
    exact bad ⟨x, hx, hc⟩
  have hl : (∑ x ∈ xs, 2 * score good ts x) < ∑ _x ∈ xs, ts.card :=
    Finset.sum_lt_sum_of_nonempty hne hs
  rw [hd] at hl
  have he : (∑ _x ∈ xs, ts.card) = xs.card * ts.card := by simp
  rw [he] at hl
  exact (lt_irrefl _) hl

theorem remaining_le_covered (ts : Finset T) (x : X)
    (h : ts.card ≤ 2 * score good ts x) :
    (ts.filter fun t => ¬ good x t).card ≤ score good ts x := by
  have hp : score good ts x + (ts.filter fun t => ¬ good x t).card = ts.card := by
    rw [← indicator_card ts (fun t => ¬ good x t)]
    unfold score
    rw [← Finset.sum_add_distrib]
    have hs : (∑ t ∈ ts, ((if good x t then (1 : ℕ) else 0) +
        (if ¬ good x t then (1 : ℕ) else 0))) = ∑ _t ∈ ts, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases hgt : good x t <;> simp [hgt]
    rw [hs]
    simp
  rw [← hp, two_mul] at h
  exact Nat.le_of_add_le_add_left h

#print axioms indicator_card
#print axioms double_count
#print axioms exists_half
#print axioms remaining_le_covered

end UCFH.Coverage
