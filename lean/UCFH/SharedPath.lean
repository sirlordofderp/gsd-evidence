import UCFH.SharedLaw

/- GSD B02 C31, C32 and C35. Trevor and Dots.
An edge (u,v,c) stipulates d(v)/d(u) ≤ c. The path proof uses a
single strictly positive function d throughout. -/
namespace UCFH.SharedPath
open Std Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {V : Type}

theorem band (a b l u : K) (hb : 0 < b) :
    (l ≤ a / b ∧ a / b ≤ u) ↔ (0 ≤ a - l*b ∧ 0 ≤ u*b - a) := by
  have hc : a / b * b = a := Field.div_mul_cancel (by grind)
  rw [← SharedLaw.ratio_iff l a b hb]
  constructor
  · rintro ⟨h1,h2⟩
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right h2 (show 0 ≤ b by grind)
    grind
  · rintro ⟨h1,h2⟩
    refine ⟨by grind, ?_⟩
    apply Classical.byContradiction
    intro bad
    have h3 := OrderedRing.mul_lt_mul_of_pos_right (show u < a / b by grind) hb
    grind

/-- One common vector s for the entire family. In the application A and
B are linear forms in s, so the right side consists of linear tests. -/
theorem compatible {S I : Type} (box : S → Prop) (A B : I → S → K) (l u : I → K)
    (positive : ∀ s, box s → ∀ i, 0 < B i s) :
    (∃ s, box s ∧ ∀ i, l i ≤ A i s / B i s ∧ A i s / B i s ≤ u i) ↔
    (∃ s, box s ∧ ∀ i, 0 ≤ A i s - l i * B i s ∧ 0 ≤ u i * B i s - A i s) := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,fun i => (band _ _ _ _ (positive s hs i)).mp (h i)⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,fun i => (band _ _ _ _ (positive s hs i)).mpr (h i)⟩

inductive Path (edge : V → V → K → Prop) : V → V → K → Prop where
  | nil (v) : Path edge v v 1
  | step {x y z p c} : Path edge x y p → edge y z c → Path edge x z (p*c)

/-- Tightness means a path with this product whose every edge is tight. -/
theorem product_bound {edge : V → V → K → Prop} (d : V → K)
    (valid : ∀ x y c, edge x y c → 0 < c ∧ d y ≤ d x * c)
    {x y : V} {p : K} (walk : Path edge x y p) :
    d y ≤ d x * p ∧
    (d y = d x * p ↔ Path (fun a b c => edge a b c ∧ d b = d a * c) x y p) := by
  have tel : ∀ {s t : V} {r : K},
      Path (fun a b c => edge a b c ∧ d b = d a * c) s t r → d t = d s * r := by
    intro s t r w
    induction w with
    | nil => grind
    | step _ e ih =>
      have := e.2
      grind
  induction walk with
  | nil => exact ⟨by grind, fun _ => .nil _, tel⟩
  | @step b c p r _ e ih =>
    obtain ⟨hr,he⟩ := valid _ _ _ e
    have h := OrderedRing.mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ r by grind)
    refine ⟨by grind, ?_, tel⟩
    intro eq
    have ht : d b = d x * p := by
      apply Classical.byContradiction
      intro hn
      have lt : d b < d x * p := by have := ih.1; grind
      have := OrderedRing.mul_lt_mul_of_pos_right lt hr
      grind
    exact .step (ih.2.mp ht) ⟨e,by grind⟩

theorem cycle {edge : V → V → K → Prop} (d : V → K)
    (pos : ∀ x, 0 < d x)
    (valid : ∀ x y c, edge x y c → 0 < c ∧ d y ≤ d x * c)
    {x : V} {p : K} (walk : Path edge x x p) : 1 ≤ p := by
  have h := (product_bound d valid walk).1
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_lt_mul_of_pos_right (show p < 1 by grind) (pos x)
  grind

/-- Actual successive mass ratios telescope along a fixed sequence.
All entries used as divisors must have positive mass. -/
def ratios (a : K) : List K → List K
  | [] => []
  | b :: bs => b / a :: ratios b bs

theorem telescope (a : K) (bs : List K) (ha : 0 < a)
    (hb : ∀ b ∈ bs, 0 < b) :
    a * (ratios a bs).prod = bs.getLast?.getD a := by
  induction bs generalizing a with
  | nil => simp [ratios]; grind
  | cons b bs ih =>
    have hc : b / a * a = b := Field.div_mul_cancel (by grind)
    have ht := ih b (hb b (by simp)) (fun z h => hb z (by simp [h]))
    rw [ratios, List.prod_cons, show a * (b / a * (ratios b bs).prod) =
      b * (ratios b bs).prod by grind, ht]
    cases bs <;> rfl

/-- For a fixed list of (actual,upper) pairs equality of products is
equivalent to simultaneous attainment, whenever all factors are positive.
Swap entries for a lower bound. -/
theorem attain (xs : List (K × K))
    (valid : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2) :
    0 < (xs.map Prod.fst).prod ∧
    (xs.map Prod.fst).prod ≤ (xs.map Prod.snd).prod ∧
    ((xs.map Prod.fst).prod = (xs.map Prod.snd).prod ↔ ∀ p ∈ xs, p.1 = p.2) := by
  induction xs with
  | nil => simp; grind
  | cons p xs ih =>
    obtain ⟨hp,le⟩ := valid p (by simp)
    obtain ⟨hA,hAB,heq⟩ := ih (fun w hw => valid w (by simp [hw]))
    have hp' : 0 < p.2 := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right le (show 0 ≤ (xs.map Prod.fst).prod by grind)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hAB (show 0 ≤ p.2 by grind)
    simp only [List.map_cons,List.prod_cons,List.forall_mem_cons]
    refine ⟨OrderedRing.mul_pos hp hA, by grind, ?_⟩
    rw [← heq]
    constructor
    · intro h
      constructor
      · apply Classical.byContradiction
        intro ne
        have := OrderedRing.mul_lt_mul_of_pos_right (show p.1 < p.2 by grind) hA
        grind
      · apply Classical.byContradiction
        intro ne
        have := OrderedRing.mul_lt_mul_of_pos_left
          (show (xs.map Prod.fst).prod < (xs.map Prod.snd).prod by grind) hp'
        grind
    · rintro ⟨h,g⟩
      rw [h,g]

/-- Multipliers on one surviving atom compound across stages. -/
theorem compound (xs : List (K × K))
    (h : ∀ p ∈ xs, 1 ≤ p.1 ∧ p.1 ≤ p.2) :
    1 ≤ (xs.map Prod.fst).prod ∧ (xs.map Prod.fst).prod ≤ (xs.map Prod.snd).prod := by
  have hb := (attain xs (fun p hp => by have := h p hp; grind)).2.1
  refine ⟨?_, hb⟩
  clear hb
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hx := (h p (by simp)).1
    have ht := ih (fun w hw => h w (by simp [hw]))
    have hh := OrderedRing.mul_le_mul_of_nonneg_right hx (show 0 ≤ (xs.map Prod.fst).prod by grind)
    rw [List.map_cons, List.prod_cons]
    grind

/-- Aggregate mass stays between the original mass and cap times that
mass when each nonnegative atom is paired with its net multiplier. -/
theorem mass (xs : List (K × K)) (cap : K)
    (h : ∀ p ∈ xs, 0 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ cap) :
    let base := (xs.map Prod.fst).sum
    let shifted := (xs.map (fun p => p.1 * p.2)).sum
    base ≤ shifted ∧ shifted ≤ cap * base := by
  induction xs with
  | nil => simp; grind
  | cons p xs ih =>
    obtain ⟨ha,hb,hc⟩ := h p (by simp)
    obtain ⟨hl,hu⟩ := ih (fun w hw => h w (by simp [hw]))
    have := OrderedRing.mul_le_mul_of_nonneg_left hb ha
    have := OrderedRing.mul_le_mul_of_nonneg_left hc ha
    simp only [List.map_cons,List.sum_cons]
    grind

/-- On a common final support, a and b are event and complement masses.
The bounds are sharp at (a,cap*b) and (cap*a,b) when those tilts are allowed. -/
theorem drift (a b u v cap : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (total : 0 < a+b)
    (hu : a ≤ u) (hv : b ≤ v) (uc : u ≤ cap*a) (vc : v ≤ cap*b) :
    a/(a+cap*b) ≤ u/(u+v) ∧ u/(u+v) ≤ (cap*a)/(cap*a+b) := by
  have u0 : 0 ≤ u := by grind
  have v0 : 0 ≤ v := by grind
  have lower : a/(a+cap*b) * (a+cap*b) = a := Field.div_mul_cancel (by grind)
  have upper : (cap*a)/(cap*a+b) * (cap*a+b) = cap*a := Field.div_mul_cancel (by grind)
  apply (band u (u+v) _ _ (by grind)).mpr
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left vc ha
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hu (show 0 ≤ cap*b by grind)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right uc hb
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left hv (show 0 ≤ cap*a by grind)
  constructor
  · have hc := congrArg (fun z : K => z * (u+v)) lower
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right
      (show u - a/(a+cap*b)*(u+v) < 0 by grind) (show 0 < a+cap*b by grind)
    grind
  · have hc := congrArg (fun z : K => z * (u+v)) upper
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right
      (show (cap*a)/(cap*a+b)*(u+v)-u < 0 by grind) (show 0 < cap*a+b by grind)
    grind

/-- Matching a path bound with one feasible law certifies an optimum
among all feasible laws, without needing to enumerate them. -/
theorem tight {edge : V → V → K → Prop} {x y : V} {p : K}
    (walk : Path edge x y p)
    (d : V → K) (pos : ∀ v, 0 < d v)
    (valid : ∀ a b c, edge a b c → 0 < c ∧ d b ≤ d a * c)
    (hit : d y = d x * p) :
    ((∀ a b c, edge a b c → 0 < c ∧ d b ≤ d a * c) ∧ d y / d x = p) ∧
    ∀ e : V → K, (∀ v, 0 < e v) →
      (∀ a b c, edge a b c → 0 < c ∧ e b ≤ e a * c) → e y / e x ≤ p := by
  constructor
  · refine ⟨valid, ?_⟩
    have h := pos x
    have he : d y / d x * d x = d y := Field.div_mul_cancel (by grind)
    apply Classical.byContradiction
    intro bad
    rcases (Std.le_total : d y / d x ≤ p ∨ p ≤ d y / d x) with hle | hle
    · have := OrderedRing.mul_lt_mul_of_pos_right (show d y / d x < p by grind) h
      grind
    · have := OrderedRing.mul_lt_mul_of_pos_right (show p < d y / d x by grind) h
      grind
  · intro e ep ev
    have h := (product_bound e ev walk).1
    exact ((band (e y) (e x) 0 p (ep x)).mpr
      ⟨by have := ep y; grind, by grind⟩).2

/-- A missing path gives no finite upper bound. Multiply every
unreachable potential by the same arbitrary factor at least one. -/
theorem scale_unreachable {edge : V → V → K → Prop} (x y : V)
    (miss : ¬ ∃ p, Path edge x y p) (d : V → K) (pos : ∀ v, 0 < d v)
    (valid : ∀ a b c, edge a b c → 0 < c ∧ d b ≤ d a * c)
    (r : K) (hr : 1 ≤ r) :
    ∃ e : V → K, (∀ v, 0 < e v) ∧ e x = d x ∧ e y = r * d y ∧
      ∀ a b c, edge a b c → 0 < c ∧ e b ≤ e a * c := by
  classical
  let reach := fun v => ∃ p, Path edge x v p
  let e := fun v => if reach v then d v else r * d v
  have hx : reach x := ⟨1, .nil x⟩
  have hy : ¬ reach y := miss
  have h0 : 0 < r := by grind
  refine ⟨e, ?_, by simp [e,hx], by simp [e,hy], ?_⟩
  · intro v
    unfold e
    split
    · exact pos v
    · exact OrderedRing.mul_pos h0 (pos v)
  · intro a b c hab
    obtain ⟨hc,h⟩ := valid _ _ _ hab
    refine ⟨hc,?_⟩
    by_cases ha : reach a
    · have hb : reach b := by
        obtain ⟨p,w⟩ := ha
        exact ⟨p*c,.step w hab⟩
      simpa [e,ha,hb] using h
    · have hmul := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ r by grind)
      have hinc := OrderedRing.mul_le_mul_of_nonneg_right hr
        (show 0 ≤ d b by have := pos b; grind)
      by_cases hb : reach b <;> simp only [e,ha,hb,ite_true,ite_false] <;> grind

end UCFH.SharedPath
