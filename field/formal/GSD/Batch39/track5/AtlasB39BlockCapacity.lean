import OneMapGrowth
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring

/-! BRG-065: independent fully visible predecessor-max recurrence and
exact inverse from its finite-horizon polynomial. No implementation theorem. -/
namespace GSD39.BlockCapacity
open scoped BigOperators
open Finset
open GSD7.Growth

section ProductRecurrence
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : ι → Type} [∀ b, Fintype (S b)] [∀ b, DecidableEq (S b)]

def move (F : ∀ b, S b → S b) (a : ι → Bool) (x : ∀ b, S b) : ∀ b, S b :=
  fun b => if a b then F b (x b) else x b

def localLoad (F : ∀ b, S b → S b) (w : ∀ b, S b → ℕ)
    (y : ∀ b, S b) (a : ι → Bool) (b : ι) : ℕ :=
  pre (fun x => if a b then F b x else x) (w b) (y b)

theorem independent_predecessor_sum (F : ∀ b, S b → S b) (w : ∀ b, S b → ℕ)
    (a : ι → Bool) (y : ∀ b, S b) :
    pre (move F a) (fun x => ∏ b, w b (x b)) y = ∏ b, localLoad F w y a b := by
  unfold localLoad
  simp only [pre]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply sum_congr rfl
  intro x _
  by_cases h : move F a x = y
  · simp only [h, if_true]
    apply prod_congr rfl
    intro b _
    have eq := congrFun h b
    simp [move] at eq
    simp [eq]
  · have ht : ∃ b, move F a x b ≠ y b := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨b,hb⟩ := ht
    simp only [h, if_false]
    symm
    apply prod_eq_zero (mem_univ b)
    change (if (if a b then F b (x b) else x b) = y b then w b (x b) else 0) = 0
    exact if_neg (show (if a b then F b (x b) else x b) ≠ y b from hb)

def jointNext (F : ∀ b, S b → S b) (w : (∀ b, S b) → ℕ) (y : ∀ b, S b) : ℕ :=
  univ.sup (fun a : ι → Bool => pre (move F a) w y)

theorem independent_max (F : ∀ b, S b → S b) (w : ∀ b, S b → ℕ) (y : ∀ b, S b) :
    jointNext F (fun x => ∏ b, w b (x b)) y =
      ∏ b, max (w b (y b)) (pre (F b) (w b) (y b)) := by
  have hm (a : ι → Bool) (b : ι) : localLoad F w y a b =
      if a b then pre (F b) (w b) (y b) else w b (y b) := by
    unfold localLoad
    cases h : a b <;> simp [h, pre]
  apply le_antisymm
  · unfold jointNext
    apply Finset.sup_le_iff.mpr
    intro a _
    rw [independent_predecessor_sum]
    apply prod_le_prod'
    intro b _
    rw [hm]
    split <;> simp
  · let a : ι → Bool := fun b => decide (w b (y b) ≤ pre (F b) (w b) (y b))
    have hh : pre (move F a) (fun x => ∏ b, w b (x b)) y =
        ∏ b, max (w b (y b)) (pre (F b) (w b) (y b)) := by
      rw [independent_predecessor_sum]
      apply prod_congr rfl
      intro b _
      rw [hm]
      by_cases h : w b (y b) ≤ pre (F b) (w b) (y b)
      · simp [a, h, max_eq_right h]
      · simp [a, h, max_eq_left (le_of_not_ge h)]
    rw [← hh]
    exact le_sup (f := fun a => pre (move F a) (fun x => ∏ b, w b (x b)) y) (mem_univ a)

def jointCounts (F : ∀ b, S b → S b) : ℕ → (∀ b, S b) → ℕ
  | 0, _ => 1
  | h+1, y => jointNext F (jointCounts F h) y

theorem joint_count_factorization (F : ∀ b, S b → S b) (H : ℕ) (y : ∀ b, S b) :
    jointCounts F H y = ∏ b, counts (F b) H (y b) := by
  induction H generalizing y with
  | zero => simp [jointCounts, counts]
  | succ h ih =>
    change jointNext F (jointCounts F h) y = _
    have he : jointCounts F h = fun x => ∏ b, counts (F b) h (x b) := funext ih
    rw [he, independent_max]
    rfl

theorem total_recurrence_product (F : ∀ b, S b → S b) (H : ℕ) :
    ∑ y : (∀ b, S b), jointCounts F H y =
      ∏ b, (Fintype.card (S b) + H * (Fintype.card (S b) - (univ.image (F b)).card)) := by
  simp only [joint_count_factorization, ← total_single]
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (fun b => (univ : Finset (S b))) (fun b y => counts (F b) H y)).symm

end ProductRecurrence

section BlockRank
variable {X : Type} [Fintype X] [DecidableEq X]

def blockMap (f : X → X) (s : ℕ) (x : Fin s → X) (i : Fin s) : X := f (x i)

theorem block_image_card (f : X → X) (s : ℕ) :
    (univ.image (blockMap f s)).card = (univ.image f).card ^ s := by
  have he : univ.image (blockMap f s) =
      Fintype.piFinset (fun _ : Fin s => univ.image f) := by
    ext y
    rw [mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨x,_,rfl⟩ i
      exact mem_image.mpr ⟨x i, mem_univ _, rfl⟩
    · intro hh
      choose x hx using fun i => mem_image.mp (hh i)
      exact ⟨x, mem_univ _, funext (fun i => (hx i).2)⟩
  rw [he,Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem block_recurrence_closed {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : X → X) (size : ι → ℕ) (H : ℕ) :
    ∑ y : (∀ b, Fin (size b) → X), jointCounts (fun b => blockMap f (size b)) H y =
      ∏ b, (Fintype.card X ^ size b + H * (Fintype.card X ^ size b - (univ.image f).card ^ size b)) := by
  simp [total_recurrence_product, block_image_card, Fintype.card_pi]

end BlockRank


namespace Inverse
open Polynomial
open scoped Polynomial

noncomputable def slope (q : ℝ) (s : ℕ) := 1-q^s

noncomputable def root (q : ℝ) (s : ℕ) := -(slope q s)⁻¹

noncomputable def lin (q : ℝ) (s : ℕ) : ℝ[X] := C (slope q s) * X + 1

noncomputable def curve (q : ℝ) (sizes : Multiset ℕ) : ℝ[X] :=
  (sizes.map (lin q)).prod

theorem eval_curve (q h : ℝ) (sizes : Multiset ℕ) :
    (curve q sizes).eval h = (sizes.map (fun s => 1+h*(1-q^s))).prod := by
  induction sizes using Multiset.induction_on with
  | empty => simp [curve]
  | cons s rest ih =>
    simp only [curve, Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, lin,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at *
    rw [ih]
    unfold slope
    ring

theorem curve_degree (q : ℝ) (sizes : Multiset ℕ) : (curve q sizes).natDegree ≤ Multiset.card sizes := by
  induction sizes using Multiset.induction_on with
  | empty => simp [curve]
  | cons s rest ih =>
    change (curve q (s ::ₘ rest)).natDegree ≤ _
    rw [curve, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hl : (lin q s).natDegree ≤ 1 := by
      unfold lin
      apply (natDegree_add_le _ _).trans
      simp only [natDegree_one, max_eq_left (Nat.zero_le _)]
      exact natDegree_mul_le.trans (by simp)
    exact natDegree_mul_le.trans (by
      change _ ≤ Multiset.card rest + 1
      have hi := Nat.add_le_add hl ih
      simpa only [curve, Nat.add_comm] using hi)

theorem curve_roots {q : ℝ} (hq : 0 < q) (hq' : q < 1) (sizes : Multiset ℕ)
    (hp : ∀ s ∈ sizes, 0 < s) : (curve q sizes).roots = sizes.map (root q) := by
  have hlin (s : ℕ) (hs : 0 < s) : (lin q s).roots = {root q s} := by
    have hd : slope q s ≠ 0 := (sub_pos.mpr (pow_lt_one hq.le hq' hs.ne')).ne'
    have he : lin q s = C (slope q s) * (X - C (root q s)) := by
      rw [lin, mul_sub, ← C_mul, root, mul_neg, mul_inv_cancel hd, map_neg, map_one]
      ring
    rw [he, roots_C_mul _ hd, roots_X_sub_C]
  induction sizes using Multiset.induction_on with
  | empty => simp [curve]
  | cons s rest ih =>
    have hr : ∀ i ∈ rest, 0 < i := fun i hi => hp i (Multiset.mem_cons_of_mem hi)
    have hz : curve q (s ::ₘ rest) ≠ 0 := by
      intro he
      have hh := eval_curve q 0 (s ::ₘ rest)
      rw [he, eval_zero] at hh
      simp at hh
    have hz' : lin q s * curve q rest ≠ 0 := by
      simpa only [curve, Multiset.map_cons, Multiset.prod_cons] using hz
    have heq : curve q (s ::ₘ rest) = lin q s * curve q rest := by
      simp only [curve, Multiset.map_cons, Multiset.prod_cons]
    rw [heq, roots_mul hz', hlin s (hp s (Multiset.mem_cons_self _ _)), ih hr]
    simp

theorem polynomial_samples_unique (p q : ℝ[X]) (k : ℕ) (T : Finset ℝ)
    (hcard : k < T.card) (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    (hT : ∀ t ∈ T, p.eval t = q.eval t) : p = q := by
  by_contra hne
  have hsub : T.val ⊆ (p-q).roots := by
    intro t ht
    apply (mem_roots (sub_ne_zero.mpr hne)).mpr
    rw [IsRoot.def, eval_sub, hT t ht, sub_self]
  exact (not_lt_of_ge ((card_le_degree_of_subset_roots hsub).trans
    ((natDegree_sub_le p q).trans (max_le hp hq)))) hcard

theorem exact_size_multiset {q : ℝ} (hq : 0 < q) (hq' : q < 1) (xs ys : Multiset ℕ)
    (hx : ∀ s ∈ xs, 0 < s) (hy : ∀ s ∈ ys, 0 < s) (k : ℕ) (T : Finset ℝ)
    (hxs : Multiset.card xs ≤ k) (hys : Multiset.card ys ≤ k) (ht : k < T.card)
    (he : ∀ t ∈ T, (curve q xs).eval t = (curve q ys).eval t) : xs = ys := by
  have hpoly := polynomial_samples_unique (curve q xs) (curve q ys) k T ht
    ((curve_degree q xs).trans hxs) ((curve_degree q ys).trans hys) he
  have hr := congrArg Polynomial.roots hpoly
  rw [curve_roots hq hq' xs hx, curve_roots hq hq' ys hy] at hr
  have hi : Function.Injective (root q) := by
    intro i j eq
    unfold root slope at eq
    have hp : q^i = q^j := by
      have he' := inv_injective (neg_injective eq)
      linarith
    exact (pow_right_strictAnti hq hq').injective hp
  exact Multiset.map_injective hi hr

end Inverse


open scoped Polynomial

theorem recurrence_is_capacity_curve {ι X : Type} [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] [Nonempty X] (f : X → X) (size : ι → ℕ) (H : ℕ) :
    ((∑ y : (∀ b, Fin (size b) → X), jointCounts (fun b => blockMap f (size b)) H y : ℕ) : ℝ) =
    (Fintype.card X : ℝ) ^ (∑ b, size b) *
      (Inverse.curve ((univ.image f).card / (Fintype.card X : ℝ))
        ((univ : Finset ι).val.map size)).eval (H:ℝ) := by
  let N := Fintype.card X
  let r := (univ.image f).card
  have hr : r ≤ N := Finset.card_le_univ _
  change _ = (N:ℝ)^_ * (Inverse.curve ((r:ℝ)/(N:ℝ)) _).eval _
  rw [block_recurrence_closed, Nat.cast_prod, Inverse.eval_curve, Multiset.map_map]
  calc
    _ = ∏ b, ((N:ℝ)^size b *
          (1 + (H:ℝ)*(1-((r:ℝ)/(N:ℝ))^size b))) := by
      apply prod_congr rfl
      intro b _
      change ((N^size b + H*(N^size b-r^size b) : ℕ):ℝ) = _
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left hr _)]
      push_cast
      rw [div_pow]
      field_simp
    _ = _ := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum]
      rfl

/-- The same two symbol-wise maps, but a singleton common action taken
synchronously, has capacity seven at H=1 rather than nine. -/
theorem shared_command_breaks_product :
    (∑ y : Bool × Bool, counts (fun _ => (false,false)) 1 y) = 7 ∧
    (∑ y : Bool, counts (fun _ => false) 1 y) ^ 2 = 9 := by
  rw [total_single, total_single]
  decide


/-- Identifiability is from the recurrence totals at actual distinct
integer horizons, with the total number of coordinates and rank known. -/
theorem observed_totals_identify {ι κ X : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X] [Nonempty X]
    (f : X → X) (hr : 0 < (univ.image f).card)
    (hr' : (univ.image f).card < Fintype.card X)
    (u : ι → ℕ) (v : κ → ℕ) (hu : ∀ b, 0 < u b) (hv : ∀ c, 0 < v c)
    (k : ℕ) (ku : ∑ b, u b = k) (kv : ∑ c, v c = k)
    (T : Finset ℕ) (hT : k < T.card)
    (he : ∀ H ∈ T, (∑ y : (∀ b, Fin (u b) → X),
      jointCounts (fun b => blockMap f (u b)) H y) =
      ∑ y : (∀ c, Fin (v c) → X), jointCounts (fun c => blockMap f (v c)) H y) :
    (univ : Finset ι).val.map u = (univ : Finset κ).val.map v := by
  let q : ℝ := ((univ.image f).card : ℝ) / (Fintype.card X : ℝ)
  have hN : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  let emb : ℕ ↪ ℝ := ⟨fun n => n, Nat.cast_injective⟩
  have upos : ∀ s ∈ (univ : Finset ι).val.map u, 0 < s := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hs
    exact hu i
  have vpos : ∀ s ∈ (univ : Finset κ).val.map v, 0 < s := by
    intro s hs
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hs
    exact hv j
  have uc : Multiset.card ((univ : Finset ι).val.map u) ≤ k := by
    rw [Multiset.card_map, Finset.card_val, ← ku]
    simpa using (Finset.sum_le_sum (s := (univ : Finset ι)) (f := fun _ => (1:ℕ))
      (g := u) (fun i _ => hu i))
  have vc : Multiset.card ((univ : Finset κ).val.map v) ≤ k := by
    rw [Multiset.card_map, Finset.card_val, ← kv]
    simpa using (Finset.sum_le_sum (s := (univ : Finset κ)) (f := fun _ => (1:ℕ))
      (g := v) (fun j _ => hv j))
  have hq : 0 < q := div_pos (by exact_mod_cast hr) hN
  have hq' : q < 1 := (div_lt_one hN).mpr (by exact_mod_cast hr')
  apply Inverse.exact_size_multiset hq hq' _ _ upos vpos k (T.map emb) uc vc
    (by simpa only [Finset.card_map] using hT)
  intro t ht
  obtain ⟨H,hH,rfl⟩ := Finset.mem_map.mp ht
  have hh := congrArg (fun n : ℕ => (n:ℝ)) (he H hH)
  dsimp only at hh
  rw [recurrence_is_capacity_curve, recurrence_is_capacity_curve, ku, kv] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ hN.ne') hh

end GSD39.BlockCapacity
