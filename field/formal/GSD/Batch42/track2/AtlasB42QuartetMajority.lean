import Mathlib.Tactic
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Fintype.Prod

/-! BRG-073: a fixed exact twelve-coordinate toy task in two presentations.
All probabilities here are counts of uniform finite classroom configurations. -/
namespace GSD42.QuartetMajority

abbrev Quartet := Fin 4 → Bool
abbrev Triple := Fin 3 → Bool
abbrev Raw := Fin 3 → Quartet
abbrev Layout := Fin 4 → Triple

def q (x : Quartet) : Quartet :=
  ![xor (x 1) (xor (x 2) (x 3)),
    xor (x 0) (xor (x 2) (x 3)),
    xor (x 0) (xor (x 1) (x 3)),
    xor (x 0) (xor (x 1) (x 2))]

/-- Reapplying the exact map preserves each original coordinate. -/
theorem quartet_involution : Function.Involutive q := by
  change ∀ x : Quartet, q (q x) = x
  decide

def oneFlip (j : Fin 4) (x : Quartet) : Quartet :=
  fun k => if k = j then !(x k) else x k

private theorem toggle_target :
    ∀ (x : Quartet) (i j : Fin 4), j ≠ i → q (oneFlip j x) i = !(q x i) := by
  decide

private theorem fresh_lane :
    ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide

def fieldFlip (r : Fin 3) (j : Fin 4) (x : Raw) : Raw :=
  fun s => if s = r then oneFlip j (x s) else x s

private theorem fieldFlip_inv (r : Fin 3) (j : Fin 4) :
    Function.Involutive (fieldFlip r j) := by
  intro x
  funext s k
  by_cases h : s = r <;> by_cases h' : k = j <;> simp [fieldFlip, oneFlip, h, h']

/-- After fixing any one raw coordinate, both values of any named derived
coordinate are realized equally often. The conditioning event is nonempty. -/
theorem one_raw_read_fair (r t : Fin 3) (j i : Fin 4) (b : Bool) :
    (∃ x : Raw, x r j = b) ∧
      Fintype.card {x : Raw // x r j = b ∧ q (x t) i = false} =
        Fintype.card {x : Raw // x r j = b ∧ q (x t) i = true} := by
  obtain ⟨k,hki,hkj⟩ := fresh_lane i j
  refine ⟨⟨fun _ _ => b,rfl⟩,?_⟩
  let e : Raw ≃ Raw := ⟨fieldFlip t k,fieldFlip t k,fieldFlip_inv t k,fieldFlip_inv t k⟩
  have same (x : Raw) : e x r j = x r j := by
    by_cases h : r = t <;> simp [e,fieldFlip,oneFlip,h,Ne.symm hkj]
  have twist (x : Raw) : q (e x t) i = !(q (x t) i) := by
    change q (fieldFlip t k x t) i = !(q (x t) i)
    simp only [fieldFlip, if_pos rfl]
    exact toggle_target (x t) i k hki
  apply Fintype.card_congr
  refine e.subtypeEquiv (fun x => ?_)
  rw [same,twist]
  cases q (x t) i <;> simp

/-- Each lane gives one of four disjoint triples. Transposing back and
reapplying the quartet map recovers the full original configuration. -/
def grouped : Raw ≃ Layout where
  toFun x := fun i r => q (x r) i
  invFun y := fun r => q (fun i => y i r)
  left_inv x := by funext r; exact quartet_involution (x r)
  right_inv y := by
    funext i r
    exact congrFun (quartet_involution (fun j => y j r)) i

theorem all_exact_answers_invert (x : Raw) : grouped.symm (grouped x) = x :=
  grouped.symm_apply_apply x

def majority (x : Triple) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

theorem triple_success_count :
    ∀ r : Fin 3, Fintype.card {x : Triple // x r = majority x} = 6 := by
  decide

def stored (x : Raw) (i : Fin 4) : Bool := majority (grouped x i)

/-- The majority of the assigned triple is an exact three-quarter success
answer for each fixed marked coordinate under the uniform source. -/
theorem grouped_success_rate (r : Fin 3) (i : Fin 4) :
    4 * Fintype.card {x : Raw // q (x r) i = stored x i} = 3 * Fintype.card Raw := by
  let S := {j : Fin 4 // j ≠ i} → Triple
  let e : Raw ≃ Triple × S := grouped.trans (Equiv.funSplitAt i Triple)
  have h (x : Raw) : q (x r) i = stored x i ↔ (e x).1 r = majority (e x).1 := by
    rfl
  let a : {x : Raw // q (x r) i = stored x i} ≃
      {y : Triple × S // y.1 r = majority y.1} := e.subtypeEquiv h
  let split : {y : Triple × S // y.1 r = majority y.1} ≃
      {x : Triple // x r = majority x} × S :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Triple => x r = majority x) (β := S)
  have success : Fintype.card {x : Raw // q (x r) i = stored x i} = 6 * Fintype.card S := by
    calc
      _ = _ := Fintype.card_congr (a.trans split)
      _ = _ := by rw [Fintype.card_prod, triple_success_count]
  have total : Fintype.card Raw = 8 * Fintype.card S := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    rfl
  rw [success,total]
  ring

/-- For every fixed coordinate the majority rule fails on some source
configuration, even though its average agreement is three quarters. -/
theorem not_pointwise_exact (r : Fin 3) (i : Fin 4) :
    ∃ x : Raw, q (x r) i ≠ stored x i := by
  have hd : ∀ j : Fin 3, ∃ w : Triple, w j ≠ majority w := by decide
  obtain ⟨w,hw⟩ := hd r
  let y : Layout := fun _ => w
  refine ⟨grouped.symm y,?_⟩
  change (grouped (grouped.symm y) i) r ≠ majority (grouped (grouped.symm y) i)
  rw [grouped.apply_symm_apply]
  exact hw

end GSD42.QuartetMajority
