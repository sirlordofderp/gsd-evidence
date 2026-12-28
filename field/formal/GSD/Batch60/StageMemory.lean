import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
namespace Review.Stage

def vertex (hi : Bool) (r : Fin 4) (j : Fin 3) : ℕ :=
  if hi then ![![0,4,2],![6,1,8],![3,10,5],![9,7,11]] r j
  else ![![0,4,2],![6,10,8],![3,1,5],![9,7,11]] r j

theorem columns : ∀ h r j, vertex h r j < 12 ∧ vertex h r j % 3 = j.val := by decide

theorem covers : ∀ h : Bool, ∀ v : Fin 12, ∃ r j, vertex h r j = v.val := by decide

theorem low_update : ∀ r j, vertex false r j % 2 = r.val / 2 := by decide

theorem high_rows : ∀ r s, (∀ j, vertex true r j % 2 = vertex true s j % 2) → r = s := by
  decide

def proper (c : ℕ → Fin 2) := ∀ v, v < 11 → c v ≠ c (v+1)

theorem alternates (c : ℕ → Fin 2) (hc : proper c) (v : ℕ) (hv : v < 12) :
    (c v = c 0 ↔ v % 2 = 0) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have ih' := ih (by omega)
    have d := hc v (by omega)
    omega

theorem high_min {Q : Type} [Fintype Q] (e : Fin 4 → Q) (d : Q → Fin 3 → Fin 2)
    (c : ℕ → Fin 2) (hc : proper c)
    (step : ∀ r j, d (e r) j = c (vertex true r j)) :
    4 ≤ Fintype.card Q := by
  have inj : Function.Injective e := by
    intro r s eq
    apply high_rows
    intro j
    have same : c (vertex true r j) = c (vertex true s j) := by rw [← step,← step,eq]
    have a := alternates c hc _ (columns true r j).1
    have b := alternates c hc _ (columns true s j).1
    omega
  simpa using Fintype.card_le_of_injective e inj

theorem low_min {Q : Type} (e : Fin 4 → Q) (d : Q → Fin 3 → Fin 2)
    (c : ℕ → Fin 2) (hc : proper c)
    (step : ∀ r j, d (e r) j = c (vertex false r j)) :
    e 0 ≠ e 2 := by
  intro eq
  have same : c 0 = c 3 := by
    change c (vertex false 0 0) = c (vertex false 2 0)
    rw [← step,← step,eq]
  have a := alternates c hc 3 (by decide)
  omega

theorem column_color (v : ℕ) : v % 3 ≠ (v+1) % 3 := by omega

theorem anchor_count (n m : ℕ)
    (k : (4 ≤ n ∧ 2 ≤ m) ∨ (1 ≤ n ∧ 3 ≤ m)) :
    5 ≤ max (n+2) (m+2) := by omega

#print axioms columns
#print axioms covers
#print axioms low_update
#print axioms high_rows
#print axioms alternates
#print axioms high_min
#print axioms low_min
#print axioms column_color
#print axioms anchor_count
end Review.Stage
