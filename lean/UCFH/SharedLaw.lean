import Std

/- GSD (UCFH), Fallback B02 C33, Trevor and Dots.
Split the atoms into named and remaining coordinates. Equal positive
base masses cancel. Both lists use ONE common normalization.
The field and order laws below come from Lean's standard library. -/
namespace UCFH.SharedLaw
open Std Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- Achieve a common probability floor on k named atoms and m others.
The inequality is cross-multiplied by the actual total mass. -/
def Feasible (k m : Nat) (R q : K) : Prop :=
  ∃ a b : List K, a.length = k ∧ b.length = m ∧
    (∀ x ∈ a, 1 ≤ x ∧ x ≤ R ∧ q * (a.sum + b.sum) ≤ x) ∧
    (∀ x ∈ b, 1 ≤ x ∧ x ≤ R)

theorem sum_floor (a : List K) (v : K) (h : ∀ x ∈ a, v ≤ x) :
    (a.length : K) * v ≤ a.sum := by
  induction a with
  | nil => simp; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons, List.sum_cons]
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem uniform_sum (n : Nat) (v : K) :
    (List.replicate n v).sum = (n : K) * v := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]; grind

/-- Sharp criterion in cross-multiplied form, including m = 0. -/
theorem sharp (k m : Nat) (R q : K) (hk : 0 < k) (hr : 1 ≤ R) :
    Feasible k m R q ↔ q * ((k : K) * R + (m : K)) ≤ R := by
  constructor
  · rintro ⟨a,b,ha,hb,ok,other⟩
    let T := a.sum + b.sum
    have hx : ∃ x, x ∈ a := by
      cases a with
      | nil => simp at ha; omega
      | cons x xs => exact ⟨x,by simp⟩
    obtain ⟨x,hx⟩ := hx
    have hq : q * T ≤ R := by
      have e := ok x hx
      unfold T
      grind
    have hA := sum_floor a (q * T) (fun y hy => (ok y hy).2.2)
    have hB := sum_floor b 1 (fun y hy => (other y hy).1)
    rw [ha] at hA
    rw [hb] at hB
    have hr0 : 0 ≤ R := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hA hr0
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hB hr0
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left hq
      (show (0 : K) ≤ (m : K) from OrderedRing.natCast_nonneg)
    have hT : 0 < T := by
      have h0 := sum_floor a 1 (fun y hy => (ok y hy).1)
      rw [ha] at h0
      have hm : (0 : K) ≤ (m : K) := OrderedRing.natCast_nonneg
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      have hj : (0 : K) ≤ (j : K) := OrderedRing.natCast_nonneg
      unfold T
      grind
    apply Classical.byContradiction
    intro fail
    have bad : R < q * ((k : K) * R + (m : K)) := by grind
    have h4 := OrderedRing.mul_lt_mul_of_pos_right bad hT
    unfold T at *
    grind
  · intro bound
    refine ⟨List.replicate k R, List.replicate m 1, by simp, by simp, ?_, ?_⟩
    · intro x hx
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      rw [uniform_sum, uniform_sum]
      grind
    · intro x hx
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      grind

/-- Divide by a strictly positive denominator in the ordered field. -/
theorem ratio_iff (q R d : K) (hd : 0 < d) : q * d ≤ R ↔ q ≤ R / d := by
  have hc : R / d * d = R := Field.div_mul_cancel (by grind)
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hlt : R / d < q := by grind
    have hmul := OrderedRing.mul_lt_mul_of_pos_right hlt hd
    grind
  · intro h
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ d by grind)
    grind

theorem optimum (k m : Nat) (R q : K) (hk : 0 < k) (hr : 1 ≤ R) :
    Feasible k m R q ↔ q ≤ R / ((k : K) * R + (m : K)) := by
  rw [sharp k m R q hk hr]
  apply ratio_iff
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hm : (0 : K) ≤ (m : K) := OrderedRing.natCast_nonneg
  have hj : (0 : K) ≤ (j : K) := OrderedRing.natCast_nonneg
  have hjr := OrderedRing.mul_le_mul_of_nonneg_right hj (show 0 ≤ R by grind)
  grind

/-- n+1 equal-base atoms. One threshold works simultaneously for every
proper subset size. For each such size the scale vector may change.
Only the all-at-once requirement is impossible. -/
theorem incompatible (n : Nat) (R q : K) (hn : 0 < n) (hr : 1 < R)
    (lo : 1 < q * ((n : K) + 1)) (hi : q * ((n : K) * R + 1) ≤ R) :
    (∀ k m : Nat, k + m = n + 1 → 0 < m → Feasible k m R q) ∧
    ¬Feasible (n + 1) 0 R q := by
  have hr1 : 1 ≤ R := by grind
  have hq : 0 ≤ q := by
    have hn0 : (0 : K) ≤ (n : K) := OrderedRing.natCast_nonneg
    apply Classical.byContradiction
    intro h
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right
      (show q ≤ 0 by grind) (show (0 : K) ≤ (n : K) + 1 by grind)
    grind
  constructor
  · intro k m count hm
    cases k with
    | zero =>
      refine ⟨[], List.replicate m 1, rfl, by simp, by simp, ?_⟩
      intro x hx
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      grind
    | succ k =>
      apply (sharp _ _ R q (Nat.succ_pos k) hr1).mpr
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      have hr0 : (0 : K) ≤ (r : K) := OrderedRing.natCast_nonneg
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left hr1 hr0
      have e : n = (k+1) + r := by omega
      subst n
      have hden : ((k+1 : Nat) : K) * R + ((r+1 : Nat) : K) ≤
          (((k+1)+r : Nat) : K) * R + 1 := by grind
      have hbound := OrderedRing.mul_le_mul_of_nonneg_left hden hq
      grind
  · intro ok
    have bound := (sharp _ _ R q (Nat.succ_pos _) hr1).mp ok
    have bad := OrderedRing.mul_lt_mul_of_pos_right lo (show 0 < R by grind)
    grind

/-- The interval for the previous theorem is nonempty. Its right
endpoint is itself a counterexample at every size ≥ 2. -/
theorem all_sizes (n : Nat) (R : K) (hn : 0 < n) (hr : 1 < R) :
    ∃ q : K, (∀ k m : Nat, k + m = n + 1 → 0 < m → Feasible k m R q) ∧
      ¬ Feasible (n + 1) 0 R q := by
  let d := (n : K) * R + 1
  have h0 : (0 : K) ≤ (n : K) := OrderedRing.natCast_nonneg
  have hm := OrderedRing.mul_le_mul_of_nonneg_right h0 (show 0 ≤ R by grind)
  have hd : 0 < d := by unfold d; grind
  have he : R / d * d = R := Field.div_mul_cancel (by grind)
  refine ⟨R / d, incompatible n R _ hn hr ?_ ?_⟩
  · apply Classical.byContradiction
    intro h
    have bad := OrderedRing.mul_le_mul_of_nonneg_right
      (show R / d * ((n : K) + 1) ≤ 1 by grind) (show 0 ≤ d by grind)
    have good := congrArg (fun v : K => v * ((n : K) + 1)) he
    unfold d at *
    grind
  · unfold d at *
    grind

end UCFH.SharedLaw
