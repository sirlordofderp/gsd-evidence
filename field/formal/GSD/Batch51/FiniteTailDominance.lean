import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GSD.Batch51.FiniteTailDominance
variable {K : Type*} [LinearOrderedField K]

def score (xs : List (K × K)) : K := (xs.map Prod.snd).prod
def deficit (xs : List (K × K)) : K := (xs.map Prod.fst).sum
def inverse (xs : List (K × K)) : List (K × K) :=
  xs.map (fun x => (x.1,x.2⁻¹))

private theorem score_nonneg (xs : List (K × K)) (h : ∀ x ∈ xs, 0 ≤ x.2) :
    0 ≤ score xs := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    simpa only [score,List.map_cons,List.prod_cons] using
      mul_nonneg (h x (List.mem_cons_self _ _))
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem tail_bound (xs : List (K × K))
    (h : ∀ x ∈ xs, 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 1-x.1 ≤ x.2) :
    0 ≤ deficit xs ∧ 1-deficit xs ≤ score xs := by
  induction xs with
  | nil => simp [deficit,score]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self _ _)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hl : 0 ≤ 1-x.1 := sub_nonneg.mpr hx.2.1
    have hn : 0 ≤ score xs := score_nonneg xs (fun y hy =>
      let z := h y (List.mem_cons_of_mem _ hy)
      (sub_nonneg.mpr z.2.1).trans z.2.2)
    simp only [deficit,score,List.map_cons,List.sum_cons,List.prod_cons]
    change 0 ≤ x.1 + deficit xs ∧
      1-(x.1+deficit xs) ≤ x.2*score xs
    refine ⟨add_nonneg hx.1 ht.1, ?_⟩
    calc
      1-(x.1+deficit xs) ≤ (1-x.1)*(1-deficit xs) := by
        nlinarith [mul_nonneg hx.1 ht.1]
      _ ≤ (1-x.1)*score xs := mul_le_mul_of_nonneg_left ht.2 hl
      _ ≤ x.2*score xs := mul_le_mul_of_nonneg_right hx.2.2 hn

theorem score_inverse (xs : List (K × K)) (h : ∀ x ∈ xs, 0 < x.2) :
    score xs * score (inverse xs) = 1 := by
  induction xs with
  | nil => simp [score,inverse]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self _ _)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [score,inverse,List.map_cons,List.prod_cons]
    change (x.2*score xs)*(x.2⁻¹*score (inverse xs)) = 1
    calc
      _ = (x.2*x.2⁻¹)*(score xs*score (inverse xs)) := by ring
      _ = 1 := by simp [ht, ne_of_gt hx]

theorem reciprocal_deficit (xs : List (K × K)) : deficit (inverse xs) = deficit xs := by
  simp [deficit,inverse,List.map_map,Function.comp_def]

theorem strict_tail_margin (xs : List (K × K)) (e : K) (he : e < 1)
    (hs : deficit xs < e)
    (h : ∀ x ∈ xs, 0 ≤ x.1 ∧ x.1 < 1 ∧ 1-x.1 ≤ x.2 ∧ 1-x.1 ≤ x.2⁻¹) :
    1-e < score xs ∧ score xs*(1-e) < 1 := by
  have lo := (tail_bound xs (fun x hx =>
    let z := h x hx
    ⟨z.1,z.2.1.le,z.2.2.1⟩)).2
  have hi := (tail_bound (inverse xs) (by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x,hx,rfl⟩
    exact ⟨(h x hx).1,(h x hx).2.1.le,(h x hx).2.2.2⟩)).2
  rw [reciprocal_deficit] at hi
  have m : 1-e < 1-deficit xs := by linarith
  have spos : 0 < score xs := (sub_pos.mpr he).trans (m.trans_le lo)
  have inv := score_inverse xs (fun x hx => (sub_pos.mpr (h x hx).2.1).trans_le (h x hx).2.2.1)
  refine ⟨m.trans_le lo, ?_⟩
  calc
    score xs*(1-e) < score xs*score (inverse xs) :=
      mul_lt_mul_of_pos_left (m.trans_le hi) spos
    _ = 1 := inv

def geometric : Nat → K → List K
  | 0, _ => []
  | n+1, a => a :: geometric n (a/4)

theorem geometric_sum_upper (n : Nat) (a : K) (ha : 0 ≤ a) :
    (geometric n a).sum ≤ 4*a/3 := by
  induction n generalizing a with
  | zero => simp [geometric]; linarith
  | succ n ih =>
    have hb : 0 ≤ a/4 := div_nonneg ha (by norm_num)
    have ht := ih (a/4) hb
    rw [geometric,List.sum_cons]
    linarith

theorem geometric_strict_margin (xs : List (K × K)) (n : Nat) (e : K)
    (he0 : 0 < e) (he1 : e < 1) (hg : xs.map Prod.fst = geometric n (e/4))
    (h : ∀ x ∈ xs, 0 ≤ x.1 ∧ x.1 < 1 ∧ 1-x.1 ≤ x.2 ∧ 1-x.1 ≤ x.2⁻¹) :
    1-e < score xs ∧ score xs*(1-e) < 1 := by
  apply strict_tail_margin xs e he1 _ h
  have hh := geometric_sum_upper n (e/4) (div_nonneg he0.le (by norm_num))
  rw [deficit,hg]
  linarith

#print axioms tail_bound
#print axioms score_inverse
#print axioms reciprocal_deficit
#print axioms strict_tail_margin
#print axioms geometric_sum_upper
#print axioms geometric_strict_margin

end GSD.Batch51.FiniteTailDominance
