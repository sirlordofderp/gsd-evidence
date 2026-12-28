import Mathlib.Tactic

/-! BRG-074: iid fair signs, exact rational uniform averages, readout cells
with a fixed assignment. No physical implementation or learned assignment. -/
namespace GSD42.FairSignGroups
open scoped BigOperators

abbrev Word (n : ℕ) := Fin n → Bool

def avg : {n : ℕ} → (Word n → ℚ) → ℚ
  | 0, f => f Fin.elim0
  | _+1, f => (avg (fun x => f (Fin.cons true x)) +
                 avg (fun x => f (Fin.cons false x))) / 2

def step (b : Bool) : ℤ := if b then 1 else -1

def signs : {n : ℕ} → Word n → ℤ
  | 0, _ => 0
  | _+1, x => step (x 0) + signs (Fin.tail x)

def walk (f : ℤ → ℚ) : ℕ → ℤ → ℚ
  | 0, z => f z
  | n+1, z => (walk f n (z+1) + walk f n (z-1)) / 2

def mu (n : ℕ) : ℚ := walk (fun z => |(z:ℚ)|) n 0

def line (n : ℕ) : ℚ := (27+7*(n:ℚ))/32

theorem independent_sign_average (n : ℕ) (f : ℤ → ℚ) (z : ℤ) :
    avg (fun x : Word n => f (z + signs x)) = walk f n z := by
  induction n generalizing z with
  | zero => simp [avg,signs,walk]
  | succ n ih =>
    simp only [avg, signs, Fin.cons_zero, Fin.tail_cons, step, if_true, Bool.false_eq_true,
      if_false, walk, ← Int.add_assoc, sub_eq_add_neg]
    rw [ih,ih]

private theorem variance (n : ℕ) (z : ℤ) :
    walk (fun s => (s:ℚ)^2) n z = (z:ℚ)^2 + n := by
  induction n generalizing z with
  | zero => simp [walk]
  | succ n ih => rw [walk,ih,ih]; push_cast; ring

private theorem walk_mono (n : ℕ) (f g : ℤ → ℚ) (h : ∀ z, f z ≤ g z) (z : ℤ) :
    walk f n z ≤ walk g n z := by
  induction n generalizing z with
  | zero => exact h z
  | succ n ih =>
    simp only [walk]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

private theorem walk_linear (n : ℕ) (f : ℤ → ℚ) (a b : ℚ) (z : ℤ) :
    walk (fun s => a * f s + b) n z = a * walk f n z + b := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [walk,walk,ih,ih]; ring

private def absNumer : ℕ → ℤ → ℕ
  | 0,z => z.natAbs
  | n+1,z => absNumer n (z+1) + absNumer n (z-1)

private theorem abs_as_fraction (n : ℕ) (z : ℤ) :
    walk (fun s => |(s:ℚ)|) n z = (absNumer n z : ℚ) / (2:ℚ)^n := by
  induction n generalizing z with
  | zero => simp [walk,absNumer,Int.cast_natAbs]
  | succ n ih => rw [walk,ih,ih,absNumer]; push_cast; rw [pow_succ]; ring

private theorem thirteen_or_more (n : ℕ) (h : 13 ≤ n) :
    mu n ≤ line n - 1/16 := by
  let c : ℚ := (25 + 7*(n:ℚ))/32
  have hn : (13:ℚ) ≤ n := by exact_mod_cast h
  have cp : 0 < c := by dsimp [c]; positivity
  have cs : (n:ℚ) ≤ c^2 := by
    dsimp [c]
    nlinarith [sq_nonneg ((n:ℚ)-13)]
  have hpoint (x : ℤ) : 2*c * |(x:ℚ)| ≤ (x:ℚ)^2 + c^2 := by
    nlinarith [sq_nonneg (|(x:ℚ)|-c), sq_abs (x:ℚ)]
  have hw := walk_mono n _ _ hpoint 0
  have hl := walk_linear n (fun z => |(z:ℚ)|) (2*c) 0 0
  have hr := walk_linear n (fun z => (z:ℚ)^2) 1 (c^2) 0
  simp only [one_mul,add_zero] at hl hr
  rw [hl,hr,variance] at hw
  have hb : 2*c * mu n ≤ 2*c*c := by
    unfold mu
    push_cast at hw
    nlinarith
  have hc : mu n ≤ c := le_of_mul_le_mul_left hb (mul_pos (by norm_num) cp)
  have he : c = line n - 1/16 := by dsimp [line,c]; ring
  exact he ▸ hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem small_integer_check :
    ∀ i : Fin 13, i.val ≠ 3 →
      32 * absNumer i.val 0 ≤ (25 + 7*i.val) * 2^i.val := by decide

theorem supporting_slack (n : ℕ) (neq : n ≠ 3) :
    mu n ≤ line n - 1/16 := by
  by_cases hn : 13 ≤ n
  · exact thirteen_or_more n hn
  · let i : Fin 13 := ⟨n,by omega⟩
    have h := small_integer_check i neq
    change 32 * absNumer n 0 ≤ (25 + 7*n) * 2^n at h
    have hc : 32 * (absNumer n 0 : ℚ) ≤ (25 + 7*(n:ℚ)) * (2:ℚ)^n := by exact_mod_cast h
    rw [mu,abs_as_fraction]
    apply (div_le_iff (show 0 < (2:ℚ)^n by positivity)).mpr
    unfold line
    linarith

theorem triple_and_sharp_bound (n : ℕ) :
    mu 3 = 3/2 ∧ mu n ≤ line n ∧ (mu n = line n ↔ n = 3) := by
  have ht : mu 3 = 3/2 := by norm_num [mu,walk]
  refine ⟨ht,?_,?_⟩
  · by_cases h : n=3
    · subst n; norm_num [ht,line]
    · linarith [supporting_slack n h]
  · constructor
    · intro h
      by_contra hn
      linarith [supporting_slack n hn]
    · rintro rfl
      norm_num [ht,line]

theorem average_mono {n : ℕ} (f g : Word n → ℚ) (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [avg]
    exact div_le_div_of_nonneg_right (add_le_add (ih _ _ (fun w => h _)) (ih _ _ (fun w => h _)))
      (by norm_num)

private theorem avg_eq_forces_pointwise {n : ℕ} (f g : Word n → ℚ)
    (h : ∀ x, f x ≤ g x) (e : avg f = avg g) : f = g := by
  induction n with
  | zero =>
    funext x
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    exact hx ▸ e
  | succ n ih =>
    let f₁ := fun x : Word n => f (Fin.cons true x)
    let f₀ := fun x : Word n => f (Fin.cons false x)
    let g₁ := fun x : Word n => g (Fin.cons true x)
    let g₀ := fun x : Word n => g (Fin.cons false x)
    have h₁ := average_mono f₁ g₁ (fun x => h _)
    have h₀ := average_mono f₀ g₀ (fun x => h _)
    change (avg f₁ + avg f₀) / 2 = (avg g₁ + avg g₀) / 2 at e
    have e₁ := ih f₁ g₁ (fun x => h _) (by linarith)
    have e₀ := ih f₀ g₀ (fun x => h _) (by linarith)
    funext x
    have hx := Fin.cons_self_tail x
    cases h0 : x 0
    · rw [h0] at hx
      exact hx ▸ congrFun e₀ (Fin.tail x)
    · rw [h0] at hx
      exact hx ▸ congrFun e₁ (Fin.tail x)

def groupScore {n : ℕ} (B : Word n → Bool) : ℚ :=
  avg (fun x => (step (B x):ℚ) * (signs x:ℚ))

theorem group_upper_and_equality {n : ℕ} (B : Word n → Bool) :
    groupScore B ≤ mu n ∧
      (groupScore B = mu n ↔
        ∀ x, signs x ≠ 0 → B x = decide (0 < signs x)) := by
  have hmu : avg (fun x : Word n => |(signs x:ℚ)|) = mu n := by
    simpa [mu] using independent_sign_average n (fun z => |(z:ℚ)|) 0
  have hp (x : Word n) : (step (B x):ℚ) * (signs x:ℚ) ≤ |(signs x:ℚ)| := by
    cases h : B x
    · simpa [step,h] using neg_le_abs (signs x:ℚ)
    · simpa [step,h] using le_abs_self (signs x:ℚ)
  refine ⟨by rw [← hmu]; exact average_mono _ _ hp, ?_⟩
  rw [← hmu]
  constructor
  · intro h x nx
    have he := congrFun (avg_eq_forces_pointwise _ _ hp h) x
    by_cases hs : 0 < signs x
    · have hq : (0:ℚ) < signs x := by exact_mod_cast hs
      cases hx : B x <;> simp_all [step,abs_of_pos hq]
    · have hneg : signs x < 0 := by omega
      have hq : (signs x:ℚ) < 0 := by exact_mod_cast hneg
      cases hx : B x <;> simp_all [step,abs_of_neg hq]
  · intro h
    unfold groupScore
    congr 1
    funext x
    by_cases hz : signs x = 0
    · simp [hz]
    · rw [h x hz]
      by_cases hs : 0 < signs x
      · have hq : (0:ℚ) < signs x := by exact_mod_cast hs
        simp [step,hs,abs_of_pos hq]
      · have hneg : signs x < 0 := by omega
        have hq : (signs x:ℚ) < 0 := by exact_mod_cast hneg
        simp [step,hs,abs_of_neg hq]

theorem triple_agreement (i : Fin 3) :
    avg (fun x : Word 3 => if x i = decide (0 < signs x) then 1 else 0) = 3/4 := by
  let acc := fun j : Fin 3 =>
    avg (fun x : Word 3 => if x j = decide (0 < signs x) then (1:ℚ) else 0)
  change acc i = _
  fin_cases i
  · change acc 0 = _; norm_num [acc,avg,signs,step,Fin.cons_succ,Fin.tail_cons]
  · change acc (0 : Fin 2).succ = _; norm_num [acc,avg,signs,step,Fin.cons_succ,Fin.tail_cons]
  · change acc (0 : Fin 1).succ.succ = _
    simp only [acc,avg,Fin.cons_succ,Fin.cons_zero]
    norm_num [signs,step,Fin.tail_cons]


private theorem constant_average (n : ℕ) (c : ℚ) : avg (fun _ : Word n => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg,ih]; ring

/-- A cell may depend on an arbitrary independent block of other fair signs.
Conditioning preserves both the maximum and its pointwise equality case. -/
theorem outside_signs_do_not_help {n k : ℕ} (B : Word k → Word n → Bool) :
    avg (fun y => groupScore (B y)) ≤ mu n ∧
      (avg (fun y => groupScore (B y)) = mu n ↔
        ∀ y x, signs x ≠ 0 → B y x = decide (0 < signs x)) := by
  have hu (y : Word k) : groupScore (B y) ≤ mu n := (group_upper_and_equality (B y)).1
  have hc := constant_average k (mu n)
  refine ⟨by rw [← hc]; exact average_mono _ _ hu, ?_⟩
  constructor
  · intro h y
    have hf := avg_eq_forces_pointwise (fun a => groupScore (B a)) (fun _ => mu n) hu (h.trans hc.symm)
    exact (group_upper_and_equality (B y)).2.mp (congrFun hf y)
  · intro h
    have hall (y : Word k) : groupScore (B y) = mu n :=
      (group_upper_and_equality (B y)).2.mpr (h y)
    simpa only [hall] using hc

/-- Sum over a supplied exhaustive finite assignment. Scores may already
include independent outside coordinates via the preceding theorem. -/
theorem assigned_groups {C : Type} [Fintype C] (size : C → ℕ) (score : C → ℚ)
    (total : ∑ c, size c = 3 * Fintype.card C) (h : ∀ c, score c ≤ mu (size c)) :
    (∑ c, score c) ≤ (3:ℚ)/2 * Fintype.card C ∧
      ((∑ c, score c) = (3:ℚ)/2 * Fintype.card C ↔
        ∀ c, size c = 3 ∧ score c = mu 3) := by
  classical
  have inter (c : C) := (triple_and_sharp_bound (size c)).2.1
  have hl (c : C) := (h c).trans (inter c)
  have hsum : ∑ c, line (size c) = (3:ℚ)/2 * Fintype.card C := by
    have hsize : (∑ c, (size c : ℚ)) = 3 * Fintype.card C := by exact_mod_cast total
    unfold line
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsize]
    simp [nsmul_eq_mul]
    ring
  refine ⟨by rw [← hsum]; exact Finset.sum_le_sum (fun c _ => hl c), ?_⟩
  constructor
  · intro eq
    have zero : ∑ c, (line (size c) - score c) = 0 := by
      rw [Finset.sum_sub_distrib,hsum,eq,sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sub_nonneg.mpr (hl c))).mp zero
    intro c
    have he := sub_eq_zero.mp (hzero c (Finset.mem_univ c))
    have hm : mu (size c) = line (size c) := le_antisymm (inter c) (he ▸ h c)
    have hs := (triple_and_sharp_bound (size c)).2.2.mp hm
    exact ⟨hs,he.symm.trans (hm.symm.trans (congrArg mu hs))⟩
  · intro he
    calc
      (∑ c, score c) = ∑ c, line (size c) := by
        apply Finset.sum_congr rfl
        intro c _
        obtain ⟨hc,hs⟩ := he c
        rw [hc,hs]
        exact (triple_and_sharp_bound 3).2.2.mpr rfl
      _ = _ := hsum

end GSD42.FairSignGroups
