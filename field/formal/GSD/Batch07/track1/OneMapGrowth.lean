import Mathlib.Tactic

namespace GSD7.Growth
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]
def pre (f : X → X) (v : X → ℕ) (y : X) := ∑ x : X, if f x = y then v x else 0
def missing (f : X → X) (y : X) : ℕ := if y ∈ univ.image f then 0 else 1
def counts (f : X → X) : ℕ → X → ℕ
| 0, _ => 1
| h+1, y => max (counts f h y) (pre f (counts f h) y)

private theorem pre_mono (f : X → X) {u v : X → ℕ} (huv : ∀ x, u x ≤ v x) (y : X) :
  pre f u y ≤ pre f v y := by
  apply Finset.sum_le_sum
  intro x _; split_ifs <;> simp [huv]

private theorem count_pos (f : X → X) (h : ℕ) (y : X) : 1 ≤ counts f h y := by
 induction h with
 | zero => rfl
 | succ k ih => exact ih.trans (le_max_left _ _)

private theorem recurrence (f : X → X) (h : ℕ) (y : X) :
 counts f (h+1) y = max 1 (pre f (counts f h) y) := by
 induction h with
 | zero => rfl
 | succ h ih =>
    change max (counts f (h+1) y) (pre f (counts f (h+1)) y) = _
    rw [ih,max_assoc,max_eq_right (pre_mono (u:=counts f h) (v:=counts f (h+1)) f (fun x => le_max_left _ _) y)]

private theorem exact_step (f : X → X) (h : ℕ) (y : X) :
 counts f (h+1) y = pre f (counts f h) y + missing f y := by
 rw [recurrence]
 by_cases hy : y ∈ univ.image f
 · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hy
   have le : 1 ≤ pre f (counts f h) y := by
    apply le_trans (count_pos f h x)
    calc
     counts f h x = (if f x = y then counts f h x else 0) := by simp [hx]
     _ ≤ _ := Finset.single_le_sum (f:=fun i => if f i = y then counts f h i else 0)
                  (fun _ _ => Nat.zero_le _) (mem_univ x)
   simp [max_eq_right le,missing,hy]
 · have miss : ∀ x, f x ≠ y := by intro x e; exact hy (mem_image.mpr ⟨x,mem_univ _,e⟩)
   simp [pre,missing,hy,miss]

theorem total_single (f : X → X) (h : ℕ) :
    ∑ x : X, counts f h x =
    Fintype.card X + h * (Fintype.card X - (univ.image f).card) := by
  classical
  induction h with
  | zero => simp [counts]
  | succ k ih =>
    simp_rw [exact_step, Finset.sum_add_distrib]
    have a : ∑ y : X, pre f (counts f k) y = ∑ x : X, counts f k x := by
      unfold pre
      rw [Finset.sum_comm]
      simp
    have b : ∑ y : X, missing f y = Fintype.card X - (univ.image f).card := by
      simp only [missing]
      have sw (y : X) : (if y ∈ univ.image f then (0:ℕ) else 1) = (if y ∉ univ.image f then 1 else 0) := by split_ifs <;> rfl
      simp_rw [sw]
      rw [←Finset.sum_filter]
      have eq : univ.filter (fun y : X => y ∉ univ.image f) = univ \ univ.image f := by ext; simp
      rw [eq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
    rw [a,b,ih,Nat.succ_mul]; omega
end GSD7.Growth
