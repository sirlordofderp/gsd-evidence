import Lean

/- Source: genesis_omega200/C112/G1/report.md.
   Fin (2^n) is the index model of all n-bit blocks. The price measured
   is the logarithmic capacity of the record at the x|y cut. -/
namespace Genesis.BlockedEquality

def OneToOne (f : A → B) := ∀ x y, f x = f y → x = y

-- Delete one occupied coordinate from the codomain, without collapsing
-- any of its other coordinates.
private def dropSlot {m : Nat} (p j : Fin (m+1)) (hne : j ≠ p) : Fin m :=
  if h : j.val < p.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by
    have hp : j.val ≠ p.val := fun e => hne (Fin.ext e)
    omega⟩

private theorem dropSlot_inj {m : Nat} (p x y : Fin (m+1))
    (hx : x ≠ p) (hy : y ≠ p)
    (h : dropSlot p x hx = dropSlot p y hy) : x = y := by
  have e := congrArg Fin.val h
  have nx : x.val ≠ p.val := fun q => hx (Fin.ext q)
  have ny : y.val ≠ p.val := fun q => hy (Fin.ext q)
  apply Fin.ext
  unfold dropSlot at e
  split at e <;> split at e <;> simp only at e <;> omega

theorem finite_capacity {n m : Nat} (f : Fin n → Fin m) (inj : OneToOne f) :
    n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact (f ⟨n, by omega⟩).elim0
    | succ m =>
      let top : Fin (n+1) := ⟨n, by omega⟩
      let lift : Fin n → Fin (n+1) := fun i => ⟨i.val, by have := i.isLt; omega⟩
      have fresh (i : Fin n) : f (lift i) ≠ f top := by
        intro h
        have eqv := congrArg Fin.val (inj _ _ h)
        have := i.isLt
        change i.val = n at eqv
        omega
      let g := fun i : Fin n => dropSlot (f top) (f (lift i)) (fresh i)
      have i2 : OneToOne g := by
        intro x y eq
        exact Fin.ext (congrArg (fun w : Fin (n+1) => w.val) (inj _ _
          (dropSlot_inj (f top) _ _ (fresh x) (fresh y) eq)))
      exact Nat.succ_le_succ (ih g i2)

def ExactCut (save : X → M) (test : M → X → Bool) : Prop :=
  ∀ x y, test (save x) y = true ↔ x = y

theorem cut_record_injective (save : X → M) (test : M → X → Bool)
    (ok : ExactCut save test) : OneToOne save := by
  intro x y h
  apply (ok x y).mp
  rw [h]
  exact (ok y y).mpr rfl

theorem cut_capacity_iff (n m : Nat) :
    (∃ (save : Fin n → Fin m) (test : Fin m → Fin n → Bool), ExactCut save test) ↔ n ≤ m := by
  constructor
  · rintro ⟨save, test, ok⟩
    exact finite_capacity save (cut_record_injective save test ok)
  · intro h
    refine ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩,
      fun j i => decide (j.val = i.val), ?_⟩
    intro x y
    simp [Fin.ext_iff]

private theorem twoPowOrder (n m : Nat) : 2^n ≤ 2^m ↔ n ≤ m := by
  induction n generalizing m with
  | zero =>
    have hp : 0 < 2^m := Nat.pow_pos (by decide)
    simp; omega
  | succ n ih =>
    cases m with
    | zero =>
      have hp : 0 < 2^n := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; simp; omega
    | succ m =>
      rw [Nat.pow_succ, Nat.pow_succ]; have h := ih m; omega

theorem exact_bits (n b : Nat) :
    (∃ (save : Fin (2^n) → Fin (2^b)) (test : Fin (2^b) → Fin (2^n) → Bool),
       ExactCut save test) ↔ n ≤ b := (cut_capacity_iff _ _).trans (twoPowOrder _ _)

-- Interleaved reads are aligned pairs. The first component is the one
-- pending bit at an odd half-step. The accumulator is equality so far.
def scan : Bool → List (Bool × Bool) → Bool
  | flag, [] => flag
  | flag, (x,y)::ps => scan (flag && decide (x = y)) ps

theorem scan_exact (ps : List (Bool × Bool)) (flag : Bool) :
    scan flag ps = true ↔ flag = true ∧ ps.map Prod.fst = ps.map Prod.snd := by
  induction ps generalizing flag with
  | nil => simp [scan]
  | cons a ps ih =>
    rcases a with ⟨x,y⟩
    simp [scan, ih, and_assoc]

end Genesis.BlockedEquality

#print axioms Genesis.BlockedEquality.finite_capacity
#print axioms Genesis.BlockedEquality.exact_bits
#print axioms Genesis.BlockedEquality.scan_exact
