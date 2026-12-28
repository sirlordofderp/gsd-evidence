import ExactRowBits
import Mathlib.Tactic

/-! CEX-014: exact static observations on four marked points. Every allowed
spectator is a partition of those same points; each query reports only the
minimal fixed width of their paired answers. -/
noncomputable section
namespace GSD36.RoundedPartitions

attribute [local instance] Classical.decEq

/-- The sole non-singleton class is the marked pair 0 and 1. -/
def merge : Fin 4 → Fin 3 := ![0, 0, 1, 2]

/-- Record the occupied outputs, not the cardinality of the ambient answer type. -/
def occupied {T : Type*} [DecidableEq T] (f : Fin 4 → T) : Finset T := Finset.univ.image f

def count {T : Type*} [DecidableEq T] (f : Fin 4 → T) : ℕ := (occupied f).card

/-- A fixed alphabet is sufficient iff it encodes enough distinct occupied outputs. -/
def Feasible {T : Type*} (f : Fin 4 → T) (L : Type*) : Prop :=
  ∃ encode : Fin 4 → L, ∃ decode : L → T, ∀ i, decode (encode i) = f i

theorem labels_exact {T L : Type*} [DecidableEq T] [Fintype L] (f : Fin 4 → T) :
    Feasible f L ↔ count f ≤ Fintype.card L := by
  let I := {y // y ∈ occupied f}
  have hcard : Fintype.card I = count f := Fintype.card_coe _
  have mem (i : Fin 4) : f i ∈ occupied f := by
    unfold occupied
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  constructor
  · rintro ⟨enc, dec, ok⟩
    have repr (y : I) : ∃ i : Fin 4, f i = y.val := by
      have h := y.property
      unfold occupied at h
      exact (Finset.mem_image.mp h).imp (fun _ k => k.2)
    choose pick hp using repr
    rw [← hcard]
    apply Fintype.card_le_of_injective (fun y : I => enc (pick y))
    intro a b hh
    apply Subtype.ext
    rw [← hp a, ← hp b, ← ok, ← ok]
    exact congrArg dec hh
  · intro h
    rw [← hcard] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    let embed (i : Fin 4) : I := ⟨f i, mem i⟩
    haveI : Nonempty I := ⟨embed 0⟩
    let d := Function.invFun e
    exact ⟨fun i => e (embed i), fun k => (d k).val,
      fun i => congrArg Subtype.val (Function.leftInverse_invFun e.injective (embed i))⟩

/-- The ceiling logarithm is the actual least width for this static label model. -/
theorem bits_exact {T : Type*} [DecidableEq T] (f : Fin 4 → T) (b : ℕ) :
    Feasible f (Fin b → Bool) ↔ Nat.clog 2 (count f) ≤ b := by
  rw [labels_exact, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.le_pow_iff_clog_le (by decide : 1 < 2)

private theorem univ_four : Finset.univ = ({0,1,2,3} : Finset (Fin 4)) := by decide

theorem discrete_count {T : Type*} [DecidableEq T] (q : Fin 4 → T) :
    count (fun i => (i, q i)) = 4 := by
  unfold count occupied
  have hi : Function.Injective (fun i : Fin 4 => (i,q i)) := fun _ _ h => congrArg Prod.fst h
  rw [Finset.card_image_of_injective _ hi]
  simp

theorem merged_count {T : Type*} [DecidableEq T] (q : Fin 4 → T) :
    count (fun i => (merge i, q i)) = if q 0 = q 1 then 3 else 4 := by
  unfold count occupied
  rw [univ_four]
  have h0 : merge 0 = 0 := rfl
  have h1 : merge 1 = 0 := rfl
  have h2 : merge 2 = 1 := rfl
  have h3 : merge 3 = 2 := rfl
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  simp only [h0,h1,h2,h3]
  by_cases h : q 0 = q 1
  · rw [if_pos h]
    simp only [h, Finset.insert_idem]
    have ha : ((0, q 1) : Fin 3 × T) ∉ ({(1, q 2), (2, q 3)} : Finset (Fin 3 × T)) := by
      simp [Prod.ext_iff]
    have hb : ((1, q 2) : Fin 3 × T) ∉ ({(2, q 3)} : Finset (Fin 3 × T)) := by
      simp [Prod.ext_iff]
    rw [Finset.card_insert_of_not_mem ha, Finset.card_insert_of_not_mem hb, Finset.card_singleton]
  · rw [if_neg h]
    have ha : ((0, q 0) : Fin 3 × T) ∉ ({(0, q 1), (1, q 2), (2, q 3)} : Finset (Fin 3 × T)) := by
      simp [Prod.ext_iff, h]
    have hb : ((0, q 1) : Fin 3 × T) ∉ ({(1, q 2), (2, q 3)} : Finset (Fin 3 × T)) := by
      simp [Prod.ext_iff]
    have hc : ((1, q 2) : Fin 3 × T) ∉ ({(2, q 3)} : Finset (Fin 3 × T)) := by
      simp [Prod.ext_iff]
    rw [Finset.card_insert_of_not_mem ha, Finset.card_insert_of_not_mem hb,
      Finset.card_insert_of_not_mem hc, Finset.card_singleton]

/-- Legal arbitrary spectator partitions are represented by their quotients. -/
def spectator (s : Setoid (Fin 4)) (i : Fin 4) : Quotient s := Quotient.mk s i
def discreteReport (s : Setoid (Fin 4)) : ℕ := Nat.clog 2 (count (fun i => (i, spectator s i)))
def mergedReport (s : Setoid (Fin 4)) : ℕ := Nat.clog 2 (count (fun i => (merge i, spectator s i)))

theorem all_spectator_counts (s : Setoid (Fin 4)) :
    count (fun i => (i, spectator s i)) = 4 ∧
    (count (fun i => (merge i, spectator s i)) = 3 ↔ s.r 0 1) ∧
    (count (fun i => (merge i, spectator s i)) = 4 ↔ ¬ s.r 0 1) := by
  refine ⟨discrete_count _, ?_⟩
  rw [merged_count]
  have eqiff : spectator s 0 = spectator s 1 ↔ s.r 0 1 :=
    ⟨Quotient.exact, Quotient.sound⟩
  by_cases h : s.r 0 1
  · simp [h, eqiff.mpr h]
  · simp [h, mt eqiff.mp h]

theorem exact_count_sets :
    Set.range (fun s => count (fun i => (i, spectator s i))) = {4} ∧
    Set.range (fun s => count (fun i => (merge i, spectator s i))) = {3,4} := by
  constructor
  · ext n
    simp [discrete_count]
  · ext n
    constructor
    · rintro ⟨s, rfl⟩
      change count (fun i => (merge i, spectator s i)) ∈ ({3,4} : Set ℕ)
      rw [merged_count]
      by_cases h : spectator s 0 = spectator s 1 <;> simp [h]
    · intro h
      rcases (show n = 3 ∨ n = 4 from by simpa using h) with rfl | rfl
      · exact ⟨⊤, (all_spectator_counts _).2.1.mpr trivial⟩
      · exact ⟨⊥, (all_spectator_counts _).2.2.mpr (by intro hh; exact (show (0 : Fin 4) ≠ 1 from by decide) hh)⟩

theorem constant_distinguishes :
    count (fun i => (i, spectator ⊤ i)) = 4 ∧
    count (fun i => (merge i, spectator ⊤ i)) = 3 ∧ (3 : ℕ) ≠ 4 :=
  ⟨discrete_count _, (all_spectator_counts _).2.1.mpr trivial,
    GSD30.ExactRowBits.rounding_loses_count.1⟩

theorem all_rounded_reports (s : Setoid (Fin 4)) :
    discreteReport s = 2 ∧ mergedReport s = 2 := by
  have four : Nat.clog 2 4 = 2 := by decide
  have three : Nat.clog 2 3 = 2 := GSD30.ExactRowBits.rounding_loses_count.2.trans four
  unfold discreteReport mergedReport
  rw [discrete_count, merged_count]
  by_cases h : spectator s 0 = spectator s 1 <;> simp [h, three, four]

theorem same_minimum_width (s : Setoid (Fin 4)) (b : ℕ) :
    (Feasible (fun i => (i, spectator s i)) (Fin b → Bool) ↔ 2 ≤ b) ∧
    (Feasible (fun i => (merge i, spectator s i)) (Fin b → Bool) ↔ 2 ≤ b) := by
  rw [bits_exact, bits_exact]
  have h := all_rounded_reports s
  change (discreteReport s ≤ b ↔ 2 ≤ b) ∧ (mergedReport s ≤ b ↔ 2 ≤ b)
  simp [h.1,h.2]

theorem rounded_profiles_do_not_recover (r : (Setoid (Fin 4) → ℕ) → ℕ) :
    ¬ (r discreteReport = count (fun i => (i, spectator ⊤ i)) ∧
      r mergedReport = count (fun i => (merge i, spectator ⊤ i))) := by
  have hp : discreteReport = mergedReport := by
    funext s
    exact (all_rounded_reports s).1.trans (all_rounded_reports s).2.symm
  rw [hp, constant_distinguishes.1, constant_distinguishes.2.1]
  rintro ⟨h4,h3⟩
  exact constant_distinguishes.2.2 (h3.symm.trans h4)

/-- Even when each next spectator is selected as a function of the full prior
rounded transcript, a finite run yields exactly the same transcript. -/
def transcript (query : List ℕ → Setoid (Fin 4)) (report : Setoid (Fin 4) → ℕ)
    (past : List ℕ) : ℕ → List ℕ
  | 0 => past
  | k+1 => transcript query report (past ++ [report (query past)]) k

theorem adaptive_reports_equal (select : List ℕ → Setoid (Fin 4)) (past : List ℕ) (n : ℕ) :
    transcript select discreteReport past n = transcript select mergedReport past n := by
  induction n generalizing past with
  | zero => rfl
  | succ n ih =>
    simp only [transcript]
    have h := all_rounded_reports (select past)
    rw [h.1, h.2]
    exact ih _

end GSD36.RoundedPartitions
