import SynchronizedCurve
import Mathlib.Data.Real.NNReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! BRG-064: inclusion-maximal predecessor sets of already specified finite,
visible transition graphs. Only nonnegative coordinate demands are priced. -/
namespace GSD39.VisiblePredecessors
noncomputable section
open scoped BigOperators NNReal
open GSD25.SynchronizedCurve

variable {V : Type} [DecidableEq V]

def score (w : V → ℝ≥0) (s : Finset V) : ℝ≥0 := ∑ v in s, w v

def value (F : Finset (Finset V)) (w : V → ℝ≥0) := F.sup (score w)

def maximalRows (F : Finset (Finset V)) : Finset (Finset V) :=
  F.filter (fun s => ∀ t ∈ F, s ⊆ t → t = s)

theorem covering_maximal (F : Finset (Finset V)) (s : Finset V) (hs : s ∈ F) :
    ∃ t ∈ maximalRows F, s ⊆ t := by
  let G := F.filter (s ⊆ ·)
  have hG : G.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, fun _ h => h⟩⟩
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image G Finset.card hG
  obtain ⟨hF,hst⟩ := Finset.mem_filter.mp ht
  refine ⟨t, Finset.mem_filter.mpr ⟨hF, ?_⟩, hst⟩
  intro u hu htu
  exact (Finset.eq_of_subset_of_card_le htu
    (hm u (Finset.mem_filter.mpr ⟨hu, fun _ h => htu (hst h)⟩))).symm

private theorem score_mono (w : V → ℝ≥0) {s t : Finset V} (h : s ⊆ t) :
    score w s ≤ score w t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => (w v).2)

theorem dominated_rows_irrelevant (F : Finset (Finset V)) (w : V → ℝ≥0) :
    value (maximalRows F) w = value F w := by
  apply le_antisymm
  · exact Finset.sup_mono (Finset.filter_subset _ _)
  · apply Finset.sup_le
    intro s hs
    obtain ⟨t,ht,hst⟩ := covering_maximal F s hs
    exact (score_mono w hst).trans (Finset.le_sup ht)

def indicator (s : Finset V) (v : V) : ℝ≥0 := if v ∈ s then 1 else 0

theorem indicator_score (s t : Finset V) : score (indicator s) t = ((t ∩ s).card : ℝ≥0) := by
  simp [score, indicator, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

theorem indicator_recovers_coverage (F : Finset (Finset V)) (hne : F.Nonempty) (s : Finset V) :
    value F (indicator s) = (s.card : ℝ≥0) ↔ ∃ t ∈ F, s ⊆ t := by
  have bound (t : Finset V) : score (indicator s) t ≤ (s.card : ℝ≥0) := by
    rw [indicator_score]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_right t s))
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup F hne (score (indicator s))
    rw [indicator_score] at he
    have hc : (t ∩ s).card = s.card := Nat.cast_inj.mp (he.symm.trans h)
    have e : t ∩ s = s := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right t s) hc.ge
    exact ⟨t, ht, Finset.inter_eq_left.mp (by rw [Finset.inter_comm, e])⟩
  · rintro ⟨t,ht,hst⟩
    apply le_antisymm (Finset.sup_le fun u _ => bound u)
    have e : t ∩ s = s := by rw [Finset.inter_comm, Finset.inter_eq_left.mpr hst]
    have he : score (indicator s) t = (s.card : ℝ≥0) := by rw [indicator_score, e]
    rw [← he]
    exact Finset.le_sup ht

private theorem maximal_of_coverage (F : Finset (Finset V)) (s : Finset V) :
    s ∈ maximalRows F ↔ (∃ t ∈ F, s ⊆ t) ∧
      ∀ u, s ⊆ u → (∃ t ∈ F, u ⊆ t) → u = s := by
  rw [maximalRows, Finset.mem_filter]
  constructor
  · rintro ⟨hs,hm⟩
    refine ⟨⟨s,hs,fun _ h => h⟩, ?_⟩
    rintro u hsu ⟨t,ht,hut⟩
    have e := hm t ht (fun _ h => hut (hsu h))
    exact Finset.Subset.antisymm (e ▸ hut) hsu
  · rintro ⟨⟨t,ht,hst⟩,hm⟩
    have e := hm t hst ⟨t,ht,fun _ h => h⟩
    exact ⟨e ▸ ht, fun t ht hst => hm t hst ⟨t,ht,fun _ h => h⟩⟩

/-- The whole nonnegative update is equivalent to its maximal predecessor rows.
Only zero-one demands are needed in the implication from update to rows. -/
theorem operator_iff_rows (F G : Finset (Finset V)) (hF : F.Nonempty) (hG : G.Nonempty) :
    (∀ w, value F w = value G w) ↔ maximalRows F = maximalRows G := by
  constructor
  · intro eq
    have covers (s : Finset V) : (∃ t ∈ F, s ⊆ t) ↔ ∃ t ∈ G, s ⊆ t := by
      rw [← indicator_recovers_coverage F hF, ← indicator_recovers_coverage G hG, eq]
    ext s
    simp only [maximal_of_coverage, covers]
  · intro eq w
    rw [← dominated_rows_irrelevant F, ← dominated_rows_irrelevant G, eq]

def incoming [Fintype V] (move : V → V) (t : V) :=
  Finset.univ.filter (fun v => move v = t)

def resetRows {n : ℕ} (aug : Bool) (s : State n) : Finset (Finset (State n)) :=
  insert {s} ((Finset.univ.filter (fun cmd : Cmd n => cmd.isSome = true ∨ aug = true)).image (fun cmd => incoming (applyOne cmd) s))

private theorem reset_rows_nonempty {n : ℕ} (aug : Bool) (s : State n) : (resetRows aug s).Nonempty :=
  ⟨{s}, Finset.mem_insert_self _ _⟩

private theorem baseline_mem {n : ℕ} (s : State n) (r : Finset (State n))
    (h : r ∈ resetRows false s) : r ∈ resetRows true s := by
  rcases Finset.mem_insert.mp h with rfl | h
  · exact Finset.mem_insert_self _ _
  · obtain ⟨cmd,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨cmd,Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,rfl⟩)

private theorem none_false_incoming {n : ℕ} (i : Fin n) :
    incoming (@applyOne n none) (i,false) = incoming (applyOne (some i)) (i,false) := by
  ext a
  rcases a with ⟨j,b⟩
  by_cases e : j = i
  · subst j; simp [incoming, applyOne, hit]
  · simp [incoming, applyOne, e]

private theorem none_true_incoming {n : ℕ} (i : Fin n) :
    incoming (@applyOne n none) (i,true) = ∅ := by
  ext a
  rcases a with ⟨j,b⟩
  simp [incoming, applyOne, hit]

/-- The new all-at-once command contributes only existing or dominated rows.
The virtual idle is present at every target, including an unreset state. -/
theorem reset_antichains_equal {n : ℕ} (s : State n) :
    maximalRows (resetRows false s) = maximalRows (resetRows true s) := by
  apply (operator_iff_rows _ _ (reset_rows_nonempty false s) (reset_rows_nonempty true s)).mp
  intro w
  apply le_antisymm
  · exact Finset.sup_mono (fun r => baseline_mem s r)
  · apply Finset.sup_le
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.le_sup (Finset.mem_insert_self _ _)
    · obtain ⟨cmd,_,rfl⟩ := Finset.mem_image.mp hr
      cases cmd with
      | some i =>
        exact Finset.le_sup (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨some i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩,rfl⟩))
      | none =>
        rcases s with ⟨i,b⟩
        cases b
        · rw [none_false_incoming]
          exact Finset.le_sup (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨some i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩,rfl⟩))
        · rw [none_true_incoming]
          simp [score]

def allReset {n : ℕ} (x : State n) : State n := (x.1,false)
def syncAt {n : ℕ} (aug : Bool) (d : ℕ) :=
  (∃ w : List (Cmd n), legal aug w ∧ run w = allReset ∧ w.length = d) ∧
    ∀ w : List (Cmd n), legal aug w → run w = allReset → d ≤ w.length

private theorem every_pair_hit {n : ℕ} (w : List (Cmd n)) (h : run w = allReset) (i : Fin n) :
    w.any (fun cmd => hit cmd i) = true := by
  have p := congrArg (fun f : State n → State n => (f (i,true)).2) h
  by_contra hno
  have hfalse : w.any (fun cmd => hit cmd i) = false := Bool.eq_false_of_not_eq_true hno
  simp [run, allReset, hfalse] at p

/-- A named word must implement the entire map, not just reset the supplied
input state. Individual commands must visit every pair; the added one visits all. -/
theorem synchronized_gap (n : ℕ) (hn : 2 ≤ n) :
    @syncAt n false n ∧ @syncAt n true 1 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · let w := List.ofFn (fun i : Fin n => some i)
    have wh (i : Fin n) : some i ∈ w :=
      (List.mem_ofFn _ _).mpr ⟨i,rfl⟩
    refine ⟨w, ?_, ?_, List.length_ofFn _⟩
    · intro c hc
      obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp hc
      exact Or.inl rfl
    · funext s
      have h : w.any (fun cmd => hit cmd s.1) = true :=
        List.any_eq_true.mpr ⟨some s.1,wh s.1,by simp [hit]⟩
      simp [run, allReset, h]
  · intro w hw h
    have mem (i : Fin n) : some i ∈ w := by
      obtain ⟨c,hc,hh⟩ := List.any_eq_true.mp (every_pair_hit w h i)
      cases c with
      | none => have absurd := hw none hc; simp [menu] at absurd
      | some j =>
        have e : j = i := by simpa [hit] using hh
        exact e ▸ hc
    let e (i : Fin n) : ↑w.toFinset := ⟨some i,List.mem_toFinset.mpr (mem i)⟩
    have hin : Function.Injective e := fun _ _ h => Option.some.inj (congrArg Subtype.val h)
    have le : n ≤ w.toFinset.card := by
      rw [← Fintype.card_coe w.toFinset]
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e hin
    exact le.trans (List.toFinset_card_le w)
  · refine ⟨[none],fun _ _ => Or.inr rfl, ?_, rfl⟩
    funext s; rfl
  · intro w _ hw
    cases w with
    | nil => cases every_pair_hit [] hw (⟨0, by omega⟩ : Fin n)
    | cons c w => simp

def constantRows (t y : Bool) : Finset (Finset Bool) :=
  insert {y} {incoming (fun _ => t) y}

def resetCount (t : Bool) (h : ℕ) (y : Bool) : ℝ≥0 :=
  if y = t then (h : ℝ≥0) + 1 else 1

/-- Two labeled constant resets have identical total curves but different
target-resolved updates, even on a unit demand at both inputs. -/
theorem total_does_not_identify :
    (∀ t y, resetCount t 0 y = 1) ∧
    (∀ t h y, value (constantRows t y) (resetCount t h) = resetCount t (h+1) y) ∧
    (∀ h, ∑ y, resetCount false h y = ∑ y, resetCount true h y) ∧
    value (constantRows false false) (fun _ => 1) ≠
      value (constantRows true false) (fun _ => 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t y; simp [resetCount]
  · intro t h y
    cases t <;> cases y <;>
      simp [value, constantRows, incoming, score, resetCount, Fintype.sum_bool,
        Finset.sup_insert, add_assoc, add_comm, add_left_comm, le_add_iff_nonneg_right]
  · intro h; simp [Fintype.sum_bool, resetCount, add_comm]
  · norm_num [value, constantRows, incoming, score, Fintype.sum_bool, Finset.sup_insert]

end
end GSD39.VisiblePredecessors
