import ClockedThresholdRows
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic

namespace GSD.Batch47.WeightedThresholdHorizon
open GSD.Batch46.ClockedThresholdRows

def Words : List (Finset ℝ) → Type
  | [] => Unit
  | a :: as => {x // x ∈ a} × Words as

instance (xs : List (Finset ℝ)) : Fintype (Words xs) := by
  induction xs with
  | nil => exact (inferInstance : Fintype Unit)
  | cons a as ih =>
    letI : Fintype (Words as) := ih
    exact (inferInstance : Fintype ({x // x ∈ a} × Words as))

def score : (xs : List (Finset ℝ)) → Words xs → ℝ
  | [], _ => 1
  | _ :: as, w => (w.1 : ℝ) * score as w.2

theorem score_pos (xs : List (Finset ℝ)) (h : ∀ a ∈ xs, ∀ x ∈ a, 0 < x)
    (w : Words xs) : 0 < score xs w := by
  induction xs with
  | nil => exact zero_lt_one
  | cons a as ih =>
    exact mul_pos (h a (List.mem_cons_self _ _) w.1 w.1.property)
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) w.2)

noncomputable def answer (t : ℝ) (ps ss : List (Finset ℝ)) (p : Words ps)
    (s : Words ss) : Bool := decide (t ≤ score ps p * score ss s)

theorem step_compat (t : ℝ) (ps ss : List (Finset ℝ)) (a : Finset ℝ)
    (x : {y // y ∈ a}) (p : Words ps) (s : Words ss) :
    answer t (a :: ps) ss (x,p) s = answer t ps (a :: ss) p (x,s) := by
  unfold answer
  change decide (t ≤ ((x : ℝ) * score ps p) * score ss s) =
    decide (t ≤ score ps p * ((x : ℝ) * score ss s))
  rw [mul_comm (x : ℝ) (score ps p), mul_assoc]

noncomputable def tick (t : ℝ) (ps ss : List (Finset ℝ)) (a : Finset ℝ)
    (x : {y // y ∈ a}) (r : Row (answer t ps (a :: ss))) :
      Row (answer t (a :: ps) ss) :=
  rowAdvance (answer t ps (a :: ss)) (answer t (a :: ps) ss)
    (fun p => (x,p)) (fun s => (x,s)) (step_compat t ps ss a x) r

noncomputable def run (t : ℝ) (ps : List (Finset ℝ)) :
    (ss : List (Finset ℝ)) → Row (answer t ps ss) → Words ss → Bool
  | [], r, _ => rowDecode (answer t ps []) r ()
  | a :: as, r, w => run t (a :: ps) as (tick t ps as a w.1 r) w.2
termination_by ss _ _ => ss.length

theorem run_correct (t : ℝ) (ss ps : List (Finset ℝ)) (p : Words ps)
    (w : Words ss) :
    run t ps ss (Quotient.mk (responseSetoid (answer t ps ss)) p) w =
      answer t ps ss p w := by
  induction ss generalizing ps with
  | nil =>
    cases w
    rw [run]
    exact row_decode_correct (answer t ps []) p ()
  | cons a as ih =>
    rcases w with ⟨x,s⟩
    rw [run]
    change run t (a :: ps) as
      (Quotient.mk (responseSetoid (answer t (a :: ps) as)) (x,p)) s =
          answer t ps (a :: as) p (x,s)
    exact (ih (a :: ps) (x,p) s).trans (step_compat t ps as a x p s)

theorem start_at_one_correct (t : ℝ) (ss : List (Finset ℝ)) (w : Words ss) :
    run t [] ss (Quotient.mk (responseSetoid (answer t [] ss)) ()) w =
      decide (t ≤ score ss w) := by
  rw [run_correct]
  simp [answer, score]

theorem positive_cutoff (t u v : ℝ) (hu : 0 < u) :
    (t ≤ u * v) ↔ (t / u ≤ v) := by
  simpa only [mul_comm v u] using (div_le_iff hu : t / u ≤ v ↔ t ≤ v * u).symm

noncomputable def suffixProducts (ss : List (Finset ℝ)) : Finset ℝ := by
  classical
  exact Finset.univ.image (score ss)

noncomputable def rank (t : ℝ) (ss : List (Finset ℝ)) (u : ℝ) : ℕ :=
  ((suffixProducts ss).filter (fun v => t / u ≤ v)).card

theorem row_eq_iff_rank_eq (t : ℝ) (ps ss : List (Finset ℝ))
    (p q : Words ps) (hp : 0 < score ps p) (hq : 0 < score ps q) :
    (responseSetoid (answer t ps ss)).r p q ↔
      rank t ss (score ps p) = rank t ss (score ps q) := by
  classical
  unfold rank
  rw [terminal_segment_card_iff]
  simp only [suffixProducts, Finset.mem_image, Finset.mem_univ, true_and]
  change (∀ s, decide (t ≤ score ps p * score ss s) =
      decide (t ≤ score ps q * score ss s)) ↔ _
  simp only [decide_eq_decide, positive_cutoff t _ _ hp, positive_cutoff t _ _ hq]
  constructor
  · intro h v ⟨s, hs⟩
    rw [← hs]
    exact h s
  · intro h s
    exact h (score ss s) ⟨s,rfl⟩

noncomputable def cutRows (t : ℝ) (ps ss : List (Finset ℝ)) :
    Fintype (Row (answer t ps ss)) := by
  classical
  exact Fintype.ofSurjective (Quotient.mk (responseSetoid (answer t ps ss)))
    Quotient.exists_rep

noncomputable def achievedRanks (t : ℝ) (ps ss : List (Finset ℝ)) : Finset ℕ :=
  Finset.univ.image (fun p => rank t ss (score ps p))

theorem cut_card_eq_ranks (t : ℝ) (ps ss : List (Finset ℝ))
    (h : ∀ a ∈ ps, ∀ x ∈ a, 0 < x) :
    @Fintype.card _ (cutRows t ps ss) = (achievedRanks t ps ss).card := by
  classical
  letI := cutRows t ps ss
  let f : Words ps → ℕ := fun p => rank t ss (score ps p)
  have same (p q : Words ps) :
      (responseSetoid (answer t ps ss)).r p q ↔ f p = f q :=
    row_eq_iff_rank_eq t ps ss p q (score_pos ps h p) (score_pos ps h q)
  let g : Row (answer t ps ss) → {n // n ∈ achievedRanks t ps ss} :=
    fun r => Quotient.liftOn r
      (fun p => ⟨f p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩)
      (fun p q he => Subtype.ext ((same p q).mp he))
  have inj : Function.Injective g := by
    intro r s
    induction r using Quotient.inductionOn with
    | _ p =>
      induction s using Quotient.inductionOn with
      | _ q =>
        intro hh
        exact Quotient.sound ((same p q).mpr (congrArg Subtype.val hh))
  have sur : Function.Surjective g := by
    intro y
    rcases Finset.mem_image.mp y.property with ⟨p, _, hp⟩
    exact ⟨Quotient.mk (responseSetoid (answer t ps ss)) p, Subtype.ext hp⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)

theorem cut_row_minimal (t : ℝ) (ps ss : List (Finset ℝ)) (S : Type)
    [Fintype S] (store : Words ps → S) (decode : S → Words ss → Bool)
    (correct : ∀ p s, decode (store p) s = answer t ps ss p s)
    (h : ∀ a ∈ ps, ∀ x ∈ a, 0 < x) :
    (achievedRanks t ps ss).card ≤ Fintype.card S := by
  rw [← cut_card_eq_ranks t ps ss h]
  letI := cutRows t ps ss
  exact cut_card_lower (answer t ps ss) store decode correct

#print axioms score_pos
#print axioms step_compat
#print axioms run_correct
#print axioms start_at_one_correct
#print axioms positive_cutoff
#print axioms row_eq_iff_rank_eq
#print axioms cut_card_eq_ranks
#print axioms cut_row_minimal

end GSD.Batch47.WeightedThresholdHorizon
