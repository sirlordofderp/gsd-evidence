import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! BRG-075 on supplied fixed independent fair triples. The signs used to
form each cell majority are calibrated and fixed. Only prediction of the
product of two signs is scored. -/
namespace GSD42.TripleTransfer
open scoped BigOperators
open Finset

abbrev Triple := Bool × Bool × Bool
inductive Position | first | second | third
  deriving DecidableEq

def coord : Position → Triple → Bool
  | .first, x => x.1
  | .second, x => x.2.1
  | .third, x => x.2.2

def maj (x : Triple) := (x.1 && x.2.1) || (x.1 && x.2.2) || (x.2.1 && x.2.2)
def flip (x : Triple) : Triple := (!x.1, !x.2.1, !x.2.2)
def sign (b : Bool) : ℚ := if b then -1 else 1

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign, Bool.xor]

private theorem sign_xor (x y : Bool) : sign (xor x y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign, Bool.xor]

def align (p : Position → Bool) (x : Triple) : Triple :=
  (xor (p .first) x.1, xor (p .second) x.2.1, xor (p .third) x.2.2)

theorem align_bijective (p : Position → Bool) : Function.Bijective (align p) := by
  have inv : Function.Involutive (align p) := by
    intro x
    rcases x with ⟨a,b,c⟩
    cases hp : p .first <;> cases hq : p .second <;> cases hr : p .third <;>
    cases a <;> cases b <;> cases c <;> simp [align, hp, hq, hr]
  exact ⟨inv.injective, inv.surjective⟩

def rawSign (p : Position → Bool) (i : Position) (x : Triple) : ℚ :=
  sign (p i) * sign (coord i x)

/-- Flipping every aligned sign flips its majority but not a pair product. -/
theorem global_flip (p : Position → Bool) (x : Triple) (i j : Position) :
    maj (flip x) = !maj x ∧
      rawSign p i (flip x)*rawSign p j (flip x) = rawSign p i x*rawSign p j x := by
  constructor
  · rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl
  · have h (k : Position) : coord k (flip x) = !coord k x := by cases k <;> rfl
    simp only [rawSign, h, sign_not]
    ring

variable {S U : Type} [Fintype S] [Fintype U]

def expect (w f : S → ℚ) : ℚ := ∑ x, w x * f x
def product (w : S → ℚ) (v : U → ℚ) (x : S × U) := w x.1 * v x.2

/-- Product law for independent records, including conditionally normalized
weights when each event only concerns its own triple. -/
theorem product_expectation (w : S → ℚ) (v : U → ℚ) (f : S → ℚ) (g : U → ℚ) :
    expect (product w v) (fun x => f x.1*g x.2) = expect w f * expect v g := by
  unfold expect
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold product
  ring

private theorem expectation_scale (w f : S → ℚ) (a : ℚ) :
    expect w (fun x => a*f x) = a*expect w f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def cell (m : Bool) (x : Triple) : ℚ := if maj x = m then 1/4 else 0

theorem cell_probabilities (m : Bool) :
    (∀ x, 0 ≤ cell m x) ∧ expect (cell m) (fun _ => 1) = 1 := by
  constructor
  · intro x; unfold cell; split <;> norm_num
  · cases m <;> norm_num [expect, Fintype.sum_prod_type, Fintype.sum_bool, cell, maj, coord, sign]

/-- A fair triple assigns 1/8 per state; seeing either majority has mass
1/2, leaving the explicitly normalized weights above. -/
theorem fair_conditioning (m : Bool) :
    expect (fun _ : Triple => 1/8) (fun s => if maj s = m then 1 else 0) = 1/2 ∧
      ∀ s, cell m s = ((if maj s = m then (1/8 : ℚ) else 0)/(1/2)) := by
  have per (x : Triple) :
      (1/8 : ℚ)*(if maj x = m then 1 else 0) = (1/2)*cell m x := by
    by_cases h : maj x = m <;> norm_num [cell, h]
  have hsum : (∑ x : Triple, cell m x) = 1 := by
    simpa only [expect, mul_one] using (cell_probabilities m).2
  constructor
  · simp only [expect, per, ← Finset.mul_sum, hsum, mul_one]
  · intro x; by_cases h : maj x = m <;> norm_num [cell, h]

/-- Conditioning two independent fair triples on their two separate
majorities is the product of the corresponding one-triple posteriors. -/
theorem pair_conditioning (m n : Bool) (s t : Triple) :
    product (cell m) (cell n) (s,t) =
      ((if maj s = m ∧ maj t = n then (1/64 : ℚ) else 0)/(1/4)) := by
  by_cases h : maj s = m <;> by_cases k : maj t = n <;> norm_num [product, cell, h, k]

private theorem unsigned_coord (m : Bool) (i : Position) :
    expect (cell m) (fun x => sign (coord i x)) = sign m / 2 := by
  cases m <;> cases i <;> norm_num [expect, Fintype.sum_prod_type, Fintype.sum_bool, cell, maj, coord, sign]

private theorem unsigned_pair (m : Bool) (i j : Position) (hne : i ≠ j) :
    expect (cell m) (fun x => sign (coord i x)*sign (coord j x)) = 0 := by
  cases i <;> cases j <;> first | exact (hne rfl).elim | cases m <;> norm_num [expect, Fintype.sum_prod_type, Fintype.sum_bool, cell, maj, coord, sign]

theorem conditional_coordinate (p : Position → Bool) (m : Bool) (i : Position) :
    expect (cell m) (rawSign p i) = sign (p i) * (sign m / 2) := by
  change expect (cell m) (fun x => sign (p i) * sign (coord i x)) = _
  rw [expectation_scale, unsigned_coord]

theorem within_mean_zero (p : Position → Bool) (m : Bool) (i j : Position) (hne : i ≠ j) :
    expect (cell m) (fun s => rawSign p i s*rawSign p j s) = 0 := by
  have factor (s : Triple) : rawSign p i s * rawSign p j s =
      (sign (p i)*sign (p j))*(sign (coord i s)*sign (coord j s)) := by
    unfold rawSign; ring
  simp only [factor, expectation_scale, unsigned_pair m i j hne, mul_zero]

theorem across_mean (p q : Position → Bool) (m n : Bool) (i j : Position) :
    expect (product (cell m) (cell n)) (fun x => rawSign p i x.1*rawSign q j x.2) =
      sign (p i)*sign (q j)*sign m*sign n/4 := by
  rw [product_expectation, conditional_coordinate, conditional_coordinate]; ring

def win (r : ℚ) (g : Bool) : ℚ := if r = sign g then 1 else 0

private theorem expected_win (w f : S → ℚ) (norm : expect w (fun _ => 1) = 1)
    (binary : ∀ x, f x = -1 ∨ f x = 1) (g : Bool) :
    expect w (fun x => win (f x) g) = (1 + sign g * expect w f)/2 := by
  have win_eq : ∀ x, win (f x) g = 1/2 + (sign g/2) * f x := by
    intro x
    rcases binary x with hx | hx <;> cases g <;> rw [hx] <;> norm_num [win, sign]
  simp only [win_eq, expect, mul_add, Finset.sum_add_distrib]
  have a : (∑ x : S, w x * (1/2 : ℚ)) = 1/2 := by
    rw [← Finset.sum_mul]
    simpa [expect] using congrArg (fun r : ℚ => r*(1/2)) norm
  have t (x : S) : w x * (sign g / 2 * f x) = (sign g/2)*(w x*f x) := by ring
  simp only [a, t]
  rw [← Finset.mul_sum]
  ring

private theorem signed_pair (a b c d : Bool) :
    (sign a*sign b)*(sign c*sign d) = -1 ∨
      (sign a*sign b)*(sign c*sign d) = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sign]

theorem within_optimal (p : Position → Bool) (m : Bool) (i j : Position) (hne : i ≠ j)
    (g : Bool) :
    expect (cell m) (fun s => win (rawSign p i s*rawSign p j s) g) = 1/2 := by
  have h := expected_win (cell m) (fun s => rawSign p i s * rawSign p j s)
    (cell_probabilities m).2
    (fun s => signed_pair (p i) (coord i s) (p j) (coord j s)) g
  rw [h, within_mean_zero p m i j hne]
  ring

/-- XOR of the two observed majorities with the calibrated polarities attains
five eighths, and every possible local guess has at most that success. -/
theorem across_optimal (p q : Position → Bool) (m n : Bool) (i j : Position) :
    let g := xor (xor (p i) (q j)) (xor m n)
    (∀ d : Bool, expect (product (cell m) (cell n))
          (fun x => win (rawSign p i x.1*rawSign q j x.2) d) ≤ 5/8) ∧
    expect (product (cell m) (cell n))
        (fun x => win (rawSign p i x.1*rawSign q j x.2) g) = 5/8 := by
  dsimp
  have norm : expect (product (cell m) (cell n)) (fun _ => 1) = 1 := by
    have h := product_expectation (cell m) (cell n) (fun _ => 1) (fun _ => 1)
    simpa only [one_mul, (cell_probabilities m).2, (cell_probabilities n).2] using h
  let g := xor (xor (p i) (q j)) (xor m n)
  have gval : sign g = sign (p i)*sign (q j)*sign m*sign n := by
    simp only [g, sign_xor]; ring
  have f (d : Bool) :
      expect (product (cell m) (cell n))
          (fun x => win (rawSign p i x.1*rawSign q j x.2) d) =
        (1 + sign d*(sign g/4))/2 := by
    have h := expected_win (product (cell m) (cell n))
      (fun x => rawSign p i x.1 * rawSign q j x.2) norm
      (fun x => signed_pair (p i) (coord i x.1) (q j) (coord j x.2)) d
    rw [h, across_mean, gval]
  exact ⟨fun d => by rw [f]; cases d <;> cases g <;> norm_num [sign],
    by rw [f g]; cases g <;> norm_num [sign]⟩

def localTrial (same : Bool) (p q : Position → Bool) (m n : Bool)
    (i j : Position) (guess : Bool) : ℚ :=
  if same then expect (cell m) (fun s => win (rawSign p i s*rawSign p j s) guess)
  else expect (product (cell m) (cell n))
    (fun x => win (rawSign p i x.1*rawSign q j x.2) guess)

def Best (payoff : Bool → ℚ) (v : ℚ) : Prop :=
  (∀ guess, payoff guess ≤ v) ∧ ∃ guess, payoff guess = v

private theorem best_value_unique (payoff : Bool → ℚ) (v r : ℚ) (h : Best payoff v) :
    Best payoff r ↔ r = v := by
  constructor
  · rintro ⟨hb,⟨j,hj⟩⟩
    obtain ⟨k,hk⟩ := h.2
    exact le_antisymm (hj ▸ h.1 j) (hk ▸ hb k)
  · rintro rfl; exact h

/-- For the supplied two-case contract, exact optimal pair success distinguishes
same triple from different triples and is unchanged by any fixed polarities.
This is not an estimator or a reconstruction procedure from uncalibrated data. -/
theorem exact_membership_risk (same : Bool) (p q : Position → Bool) (m n : Bool)
    (i j : Position) (distinct : same = true → i ≠ j) (v : ℚ) :
    Best (localTrial same p q m n i j) v ↔
      (same = true ∧ v = 1/2) ∨ (same = false ∧ v = 5/8) := by
  cases same with
  | false =>
    simp only [localTrial, Bool.false_eq_true, ite_false, false_and, true_and, false_or]
    apply best_value_unique
    have h := across_optimal p q m n i j
    exact ⟨h.1, _, h.2⟩
  | true =>
    simp only [localTrial, if_pos rfl, Bool.true_eq_false, false_and, true_and, or_false]
    apply best_value_unique
    have h (g : Bool) := within_optimal p m i j (distinct rfl) g
    exact ⟨fun g => (h g).le, false, h false⟩

end GSD42.TripleTransfer
