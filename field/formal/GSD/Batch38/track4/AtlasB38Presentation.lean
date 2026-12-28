import NamedPaths
import AtlasB32BoundedObservations
import FiniteHorizon

/-! MS-005: the quotient-fiber distance formula, the exact three-state
counterexample, the domain-sensitive partial-action contract, and the
remaining-horizon invariant of the earlier representative machine. -/
namespace GSD38.Presentation
noncomputable section

open GSD28.NamedPaths
open scoped NNReal ENNReal

variable {A X Y O : Type}

/-- Unit prices in the existing directed distance really count invocations. -/
theorem unit_word_cost (w : List A) :
    cost (fun _ : A => (1 : ℝ≥0)) w = w.length := by
  induction w with
  | nil => simp [cost]
  | cons _ w ih => simp [cost, ih, add_comm]

abbrev unitDist (T : A → X → X) (x y : X) : ℝ≥0∞ :=
  dist T (fun _ => 1) x y

/-- The path set to a quotient target is the union of the path sets to every
point of its fiber. This is equality of extended distances, including infinity. -/
theorem quotient_fiber_distance (T : A → X → X) (S : A → Y → Y) (q : X → Y)
    (hq : ∀ a x, q (T a x) = S a (q x)) (x : X) (c : Y) :
    unitDist S (q x) c = ⨅ y : {y // q y = c}, unitDist T x y.1 := by
  apply le_antisymm
  · apply le_iInf
    intro y
    unfold unitDist dist
    apply le_iInf
    intro w
    have hit : run S (q x) w.1 = c := (run_commutes T S q hq x w.1).symm.trans
      ((congrArg q w.2).trans y.2)
    exact iInf_le _ (⟨w.1,hit⟩ : {w : List A // run S (q x) w = c})
  · unfold unitDist dist
    apply le_iInf
    intro w
    let y : {y // q y = c} := ⟨run T x w.1, (run_commutes T S q hq x w.1).trans w.2⟩
    exact (iInf_le _ y).trans (dist_le_cost T (fun _ => 1) x w.1)

/-- With unit prices and a reachable target, the shortest length is attained
without requiring finiteness of the alphabet. -/
theorem unit_minimum (T : A → X → X) (x y : X) (hit : ∃ w, run T x w = y) :
    ∃ w, run T x w = y ∧ (cost (fun _ => 1) w : ℝ≥0∞) = unitDist T x y := by
  classical
  let p (k : ℕ) := ∃ w : List A, w.length = k ∧ run T x w = y
  have hp : ∃ k, p k := by
    obtain ⟨w,hw⟩ := hit
    exact ⟨w.length,w,rfl,hw⟩
  obtain ⟨w,hl,hw⟩ := Nat.find_spec hp
  refine ⟨w,hw,le_antisymm ?_ ?_⟩
  · apply le_iInf
    intro v
    have hmin : w.length ≤ v.1.length := hl ▸ Nat.find_min' hp ⟨v.1,rfl,v.2⟩
    rw [unit_word_cost, unit_word_cost]
    exact ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hmin)
  · rw [← hw]
    exact dist_le_cost T _ _ _

/-- A genuine quotient class is a nonempty fiber. Its infimum is a minimum
even when the class is unreachable (then every distance there is infinite). -/
theorem quotient_fiber_minimum (T : A → X → X) (S : A → Y → Y) (q : X → Y)
    (hq : ∀ a x, q (T a x) = S a (q x)) (x z : X) :
    ∃ y : X, q y = q z ∧ unitDist T x y = unitDist S (q x) (q z) ∧
      ∀ t, q t = q z → unitDist T x y ≤ unitDist T x t := by
  have inf := quotient_fiber_distance T S q hq x (q z)
  have lower (t : X) (ht : q t = q z) : unitDist S (q x) (q z) ≤ unitDist T x t :=
    inf.trans_le (iInf_le _ (⟨t,ht⟩ : {y // q y = q z}))
  by_cases hit : ∃ w, run S (q x) w = q z
  · obtain ⟨w,hw,hc⟩ := unit_minimum S (q x) (q z) hit
    have hy := (run_commutes T S q hq x w).trans hw
    have e : unitDist T x (run T x w) = unitDist S (q x) (q z) :=
      le_antisymm ((dist_le_cost T (fun _ => 1) x w).trans_eq hc) (lower _ hy)
    exact ⟨_,hy,e,fun t ht => e.trans_le (lower t ht)⟩
  · have e : unitDist S (q x) (q z) = ⊤ := by
      by_contra h
      exact hit ((dist_finite_iff S (fun _ => 1) (q x) (q z)).mp (lt_top_iff_ne_top.mpr h))
    have same : unitDist T x z = unitDist S (q x) (q z) := by
      apply le_antisymm
      · rw [e]; exact le_top
      · exact lower z rfl
    exact ⟨z,rfl,same,fun t ht => same.trans_le (lower t ht)⟩

def threeStep (_ : Unit) (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else 2

def threeRead (x : Fin 3) : Bool := decide (x = 2)

/-- The precise manuscript fixture: 0→1→2→2, read whether the state is 2. -/
theorem three_state_boundary :
    (threeStep () 0, threeStep () 1, threeStep () 2) = (1,2,2) ∧
      (GSD32.BoundedObservations.bounded threeStep threeRead 0).r 0 1 ∧
      ¬ (GSD32.BoundedObservations.bounded threeStep threeRead 0).r
        (threeStep () 0) (threeStep () 1) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro w h
    cases w with
    | nil => rfl
    | cons a w => simp at h
  · intro h
    exact Bool.noConfusion (h [] (by decide))

theorem no_same_depth_encoder :
    ¬ ∃ f : GSD32.BoundedObservations.Cut threeStep threeRead 0 →
          GSD32.BoundedObservations.Cut threeStep threeRead 0,
        ∀ x, f (Quotient.mk (GSD32.BoundedObservations.bounded threeStep threeRead 0) x) =
          Quotient.mk (GSD32.BoundedObservations.bounded threeStep threeRead 0) (threeStep () x) := by
  rintro ⟨f,h⟩
  have e := congrArg f (Quotient.sound three_state_boundary.2.1)
  rw [h 0, h 1] at e
  exact three_state_boundary.2.2 (Quotient.exact e)

def partialStep (T : A → X → Option X) (a : A) (s : Option X) :=
  s.bind (T a)

def markedAnswer (T : A → X → Option X) (obs : X → O) (x : X) (w : List A) :=
  (GSD32.BoundedObservations.run (partialStep T) w (some x)).map obs

/-- Bounded partial-action agreement keeps the entire legality domain as
well as equality of answers where both continuations are legal. -/
theorem partial_action_domains (T : A → X → Option X) (obs : X → O)
    (h : ℕ) (x y : X) :
    let ans := fun z (w : {w : List A // w.length ≤ h}) => markedAnswer T obs z w.1
    ans x = ans y ↔
      (∀ w, GSD32.BoundedObservations.legal ans x w ↔ GSD32.BoundedObservations.legal ans y w) ∧
      GSD32.BoundedObservations.commonAgrees ans x y :=
  GSD32.BoundedObservations.exact_partial_compare
    (fun z (w : {w : List A // w.length ≤ h}) => markedAnswer T obs z w.1) x y

def optionalMove (_ : Unit) (x : Bool) : Option Bool := if x then some x else none

/-- Constant successful readout hides the difference only when illegality
itself is dropped. Here a single action is legal from just one state. -/
theorem legality_changes_answer :
    let ans := markedAnswer optionalMove (fun _ => ())
    GSD32.BoundedObservations.commonAgrees ans false true ∧
      ans false [()] ≠ ans true [()] := by
  dsimp
  refine ⟨?_, by decide⟩
  rintro w ⟨⟩ ⟨⟩ _ _
  rfl

private theorem bank_append (T : A → X → X) (p u : List A) (x : X) :
    GSD6.Horizon.run T (p++u) x = GSD6.Horizon.run T u (GSD6.Horizon.run T p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (T a x)

/-- After each consumed prefix, the representative of the fixed H-row
label is correct for every suffix within the remaining horizon H−|p|.
No time argument or new access to the original world enters the update. -/
theorem representative_remainder (T : A → X → X) (obs : X → O) (H : ℕ)
    (x : X) (p : List A) (hp : p.length ≤ H) :
    let q := GSD6.Horizon.run (GSD6.Horizon.step T obs H) p (GSD6.Horizon.enc T obs H x)
    ∀ u : List A, u.length ≤ H-p.length →
      obs (GSD6.Horizon.run T u (GSD6.Horizon.rep T obs H q)) =
        obs (GSD6.Horizon.run T u (GSD6.Horizon.run T p x)) := by
  intro q u hu
  have hpU : (p++u).length ≤ H := by simp only [List.length_append]; omega
  have huH : u.length ≤ H := by omega
  have whole := GSD6.Horizon.attained T obs H x (p++u) hpU
  rw [bank_append, bank_append] at whole
  change obs (GSD6.Horizon.rep T obs H
    (GSD6.Horizon.run (GSD6.Horizon.step T obs H) u q)) = _ at whole
  have hrep : GSD6.Horizon.enc T obs H (GSD6.Horizon.rep T obs H q) = q :=
    Subtype.ext (Classical.choose_spec q.2)
  have tail := GSD6.Horizon.attained T obs H (GSD6.Horizon.rep T obs H q) u huH
  change obs (GSD6.Horizon.rep T obs H
    (GSD6.Horizon.run (GSD6.Horizon.step T obs H) u
      (GSD6.Horizon.enc T obs H (GSD6.Horizon.rep T obs H q)))) = _ at tail
  rw [hrep] at tail
  exact tail.symm.trans whole

end
end GSD38.Presentation
