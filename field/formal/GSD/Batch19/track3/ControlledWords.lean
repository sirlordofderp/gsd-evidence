import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic

namespace GSD.B19.ControlledWords

/-- Coordinates are numbered so that the controlled XOR is on the last bit. -/
abbrev State (n : ℕ) := Fin (n + 1) → Bool

def step {n : ℕ} (b : Bool) (x : State n) : State n :=
  Fin.lastCases (Bool.xor b (x 0)) (fun j => x j.succ)

def back {n : ℕ} (b : Bool) (x : State n) : State n :=
  Fin.cases (Bool.xor b (x (Fin.last n))) (fun j => x j.castSucc)

def zeroState (n : ℕ) : State n := fun _ => false

theorem step_back {n : ℕ} (b : Bool) (x : State n) : step b (back b x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [step, back, ← Bool.xor_assoc]
  · simp [step, back]

theorem back_step {n : ℕ} (b : Bool) (x : State n) : back b (step b x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [step, back, ← Bool.xor_assoc]
  · simp [step, back]

def run {n : ℕ} : List Bool → State n → State n
  | [], x => x
  | b :: w, x => run w (step b x)

def origin (n : ℕ) : List Bool → State n
  | [] => zeroState n
  | b :: w => back b (origin n w)

theorem run_zero_iff {n : ℕ} (w : List Bool) (x : State n) :
    run w x = zeroState n ↔ x = origin n w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
      simp only [run, origin, ih]
      constructor
      · intro h
        simpa [back_step] using congrArg (back b) h
      · intro h
        simpa [step_back] using congrArg (step b) h

theorem origin_eq_zero_padded_word {n : ℕ} (w : List Bool) (hw : w.length ≤ n + 1)
    (i : Fin (n + 1)) : origin n w i = w.getD i.val false := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
      have hTail : w.length ≤ n := by simpa using hw
      refine Fin.cases ?_ (fun j => ?_) i
      · have hz : w.getD n false = false :=
          List.getD_eq_default w false hTail
        simp [origin, back, ih (by omega) (Fin.last n), hz]
      · simpa [origin, back] using ih (by omega) j.castSucc

def wordOrigin (n k : ℕ) (w : Fin k → Bool) : State n := origin n (List.ofFn w)

theorem wordOrigin_injective {n k : ℕ} (hk : k ≤ n + 1) :
    Function.Injective (wordOrigin n k) := by
  intro a b h
  funext i
  have hi : i.val < n + 1 := lt_of_lt_of_le i.isLt hk
  have ha : i.val < (List.ofFn a).length := by simp
  have hb : i.val < (List.ofFn b).length := by simp
  have he := congrFun h (⟨i.val, hi⟩ : Fin (n + 1))
  simpa [wordOrigin, origin_eq_zero_padded_word, hk,
    List.getD_eq_get _ _ ha, List.getD_eq_get _ _ hb, List.get_ofFn] using he

/-- Read out the indicator of zero after executing the word. -/
noncomputable def readout {n : ℕ} (w : List Bool) (x : State n) : ℝ := by
  classical
  exact if run w x = zeroState n then 1 else 0

theorem readout_eq_basis {n : ℕ} (w : List Bool) :
    readout (n := n) w = Pi.basisFun ℝ (State n) (origin n w) := by
  classical
  funext x
  by_cases h : x = origin n w
  · subst x
    simp [readout, run_zero_iff, Pi.basisFun_apply]
  · have hx : origin n w ≠ x := Ne.symm h
    simp [readout, run_zero_iff, h, hx, Pi.basisFun_apply, Pi.single_apply]

theorem horizon_readouts_independent {n k : ℕ} (hk : k ≤ n + 1) :
    LinearIndependent ℝ (fun w : Fin k → Bool => readout (n := n) (List.ofFn w)) := by
  simpa only [Function.comp_def, wordOrigin, readout_eq_basis] using
    (Pi.basisFun ℝ (State n)).linearIndependent.comp _ (wordOrigin_injective hk)

theorem exponential_dimension_bound {n k : ℕ} (hk : k ≤ n + 1)
    (V : Submodule ℝ (State n → ℝ))
    (hV : ∀ w : Fin k → Bool, readout (n := n) (List.ofFn w) ∈ V) :
    2 ^ k ≤ FiniteDimensional.finrank ℝ V := by
  let f : (Fin k → Bool) → V := fun w => ⟨_, hV w⟩
  have hli : LinearIndependent ℝ f :=
    (horizon_readouts_independent (n := n) hk).of_comp V.subtype
  simpa [Fintype.card_fun] using hli.fintype_card_le_finrank

theorem readout_padding {n k : ℕ} (hk : k ≤ n + 1) (w : List Bool) (hw : w.length ≤ k) :
    ∃ v : Fin k → Bool, readout (n := n) w = readout (n := n) (List.ofFn v) := by
  let v : Fin k → Bool := fun j => w.getD j.val false
  refine ⟨v, ?_⟩
  have hl : (List.ofFn v).length = k := by simp
  have he : origin n w = origin n (List.ofFn v) := by
    funext i
    rw [origin_eq_zero_padded_word w (hw.trans hk),
      origin_eq_zero_padded_word (List.ofFn v) (by omega)]
    by_cases hi : i.val < k
    · have hi' : i.val < (List.ofFn v).length := by omega
      rw [List.getD_eq_get _ _ hi', List.get_ofFn]
      rfl
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  rw [readout_eq_basis, readout_eq_basis, he]

noncomputable def horizonSpan (n k : ℕ) : Submodule ℝ (State n → ℝ) :=
  Submodule.span ℝ
    (insert (fun _ => 1) {f | ∃ w : List Bool, w.length ≤ k ∧ f = readout (n := n) w})

noncomputable def indexedReads (n k : ℕ) : Option (Fin k → Bool) → (State n → ℝ) :=
  fun o => o.casesOn' (fun _ => 1) (fun w => readout (List.ofFn w))

theorem horizonSpan_eq_indexed {n k : ℕ} (hk : k ≤ n + 1) :
    horizonSpan n k = Submodule.span ℝ (Set.range (indexedReads n k)) := by
  unfold horizonSpan
  congr 1
  ext f
  simp only [Set.mem_insert_iff, Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact ⟨none, rfl⟩
    · obtain ⟨v, hv⟩ := readout_padding (n := n) hk w hw
      exact ⟨some v, hv.symm⟩
  · rintro ⟨a, rfl⟩
    cases a with
    | none => exact Or.inl rfl
    | some v =>
        exact Or.inr ⟨List.ofFn v, by simp, rfl⟩

theorem horizon_readouts_with_constant_independent {n k : ℕ} (hk : k < n + 1) :
    LinearIndependent ℝ (indexedReads n k) := by
  unfold indexedReads
  apply linearIndependent_option'.2
  refine ⟨horizon_readouts_independent hk.le, ?_⟩
  let z : State n := fun i => decide (i.val = k)
  let i : Fin (n + 1) := ⟨k, hk⟩
  have vz : ∀ v : Fin k → Bool, readout (List.ofFn v) z = 0 := by
    intro v
    have hor : origin n (List.ofFn v) i = false := by
      rw [origin_eq_zero_padded_word _ (by simpa using hk.le)]
      exact List.getD_eq_default _ _ (by simp [i])
    have hn : z ≠ origin n (List.ofFn v) := by
      intro h
      have hi := congrFun h i
      simp [z, i, hor] at hi
    simp [readout, run_zero_iff, hn]
  let ev : (State n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj z
  have span_le : Submodule.span ℝ
      (Set.range (fun v : Fin k → Bool => readout (List.ofFn v))) ≤
      LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    exact vz v
  intro hc
  have hadd := LinearMap.mem_ker.mp (span_le hc)
  change (1 : ℝ) = 0 at hadd
  exact one_ne_zero hadd

theorem horizon_dimension_before_full {n k : ℕ} (hk : k < n + 1) :
    FiniteDimensional.finrank ℝ (horizonSpan n k) = 2 ^ k + 1 := by
  rw [horizonSpan_eq_indexed hk.le, finrank_span_eq_card (horizon_readouts_with_constant_independent hk)]
  simp [Fintype.card_fun]

theorem horizon_dimension_full (n : ℕ) :
    FiniteDimensional.finrank ℝ (horizonSpan n (n + 1)) = 2 ^ (n + 1) := by
  apply le_antisymm
  · simpa [FiniteDimensional.finrank_pi, Fintype.card_fun] using
      (Submodule.finrank_le (horizonSpan n (n + 1)))
  · apply exponential_dimension_bound le_rfl
    intro w
    apply Submodule.subset_span
    exact Set.mem_insert_of_mem _ ⟨List.ofFn w, by simp, rfl⟩

/-- Rank beyond the known constant coordinate, for the declared readouts. -/
theorem horizon_nonconstant_dimension {n k : ℕ} (hk : k ≤ n + 1) :
    FiniteDimensional.finrank ℝ (horizonSpan n k) - 1 = min (2 ^ k) (2 ^ (n + 1) - 1) := by
  rcases lt_or_eq_of_le hk with h | rfl
  · have hp : 2 ^ k < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) h
    rw [horizon_dimension_before_full h, Nat.min_eq_left (by omega)]
    simp
  · rw [horizon_dimension_full, Nat.min_eq_right (Nat.sub_le ..)]

end GSD.B19.ControlledWords
