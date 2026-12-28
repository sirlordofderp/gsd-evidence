import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! C72/G5, line 2: per-component bounds after flipping coordinates so
the zero word is a mode. Boolean predicates are tested on words of precisely
the prescribed length. No assumption is made about other word lengths. -/
namespace GSD.B27.IndependentCube
noncomputable section

abbrev Event := List Bool → Bool

def sectionAt (C : Event) (b : Bool) : Event := fun x => C (b :: x)

def disjointAt (n : ℕ) (C D : Event) : Prop :=
  ∀ x, x.length = n → ¬ (C x = true ∧ D x = true)

/-- No internal edge: recursively forbids edges inside each section and
between the two sections at the same suffix. -/
def independent : ℕ → Event → Prop
  | 0, _ => True
  | n+1, C => independent n (sectionAt C false) ∧ independent n (sectionAt C true)
       ∧ disjointAt n (sectionAt C false) (sectionAt C true)

def valid : List ℝ → Prop
  | [] => True
  | p :: ps => 0 ≤ p ∧ p ≤ 1 / 2 ∧ valid ps

def mass : List ℝ → Event → ℝ
  | [], C => if C [] then 1 else 0
  | p :: ps, C => (1 - p) * mass ps (sectionAt C false) + p * mass ps (sectionAt C true)

def bias : List ℝ → ℝ
  | [] => 1
  | p :: ps => (1 - 2*p) * bias ps

def modalMass : List ℝ → ℝ
  | [] => 1
  | p :: ps => (1 - p) * modalMass ps

def mode : List ℝ → List Bool
  | [] => []
  | _ :: ps => false :: mode ps

theorem empty_mass (ps : List ℝ) : mass ps (fun _ => false) = 0 := by
  induction ps with
  | nil => simp [mass]
  | cons p ps ih =>
    change (1 - p) * mass ps (fun _ => false) + p * mass ps (fun _ => false) = 0
    simp [ih]

/-- The product in the estimate is the actual probability of the all-zero atom. -/
theorem mode_probability (ps : List ℝ) :
    mass ps (fun x => decide (x = mode ps)) = modalMass ps := by
  induction ps with
  | nil => simp [mass,mode,modalMass]
  | cons p ps ih =>
    simp only [mass,modalMass]
    have hz : sectionAt (fun x => decide (x = mode (p :: ps))) false =
        (fun x => decide (x = mode ps)) := by funext x; simp [sectionAt,mode]
    have ho : sectionAt (fun x => decide (x = mode (p :: ps))) true =
        (fun _ => false) := by funext x; simp [sectionAt,mode]
    rw [hz,ho,ih,empty_mass]
    simp

theorem disjoint_mass (ps : List ℝ) (ok : valid ps) (C D : Event)
    (hd : disjointAt ps.length C D) : mass ps C + mass ps D ≤ 1 := by
  induction ps generalizing C D with
  | nil =>
    have hn := hd [] rfl
    cases hC : C [] <;> cases hD : D [] <;> simp_all [mass]
  | cons p ps ih =>
    obtain ⟨hp, hu, hs⟩ := ok
    have sub (b : Bool) : disjointAt ps.length (sectionAt C b) (sectionAt D b) := by
      intro xs h
      exact hd (b :: xs) (by simp [h])
    have ha := ih hs _ _ (sub false)
    have hb := ih hs _ _ (sub true)
    simp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-p by linarith),
                    mul_le_mul_of_nonneg_left hb hp]

theorem independent_mass (ps : List ℝ) (ok : valid ps) (C : Event)
    (hi : independent ps.length C) : 2 * mass ps C ≤ 1 + bias ps := by
  induction ps generalizing C with
  | nil =>
    cases h : C [] <;> simp [mass,bias,h]
    linarith
  | cons p ps ih =>
    obtain ⟨hp, hu, hs⟩ := ok
    obtain ⟨hl, _, hd⟩ := hi
    have hA := ih hs _ hl
    have hAB := disjoint_mass ps hs _ _ hd
    simp only [mass,bias]
    nlinarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 1 - 2*p by linarith),
                    mul_le_mul_of_nonneg_left hAB (show 0 ≤ 2*p by linarith)]

theorem excluding_mode (ps : List ℝ) (ok : valid ps) (C : Event)
    (hi : independent ps.length C) (hm : C (mode ps) = false) : 2 * mass ps C ≤ 1 := by
  induction ps generalizing C with
  | nil =>
    change C [] = false at hm
    simp [mass,hm]
  | cons p ps ih =>
    obtain ⟨hp, hu, hs⟩ := ok
    obtain ⟨hl, _, hd⟩ := hi
    have hA := ih hs _ hl hm
    have hAB := disjoint_mass ps hs _ _ hd
    simp only [mass]
    nlinarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 1 - 2*p by linarith),
                    mul_le_mul_of_nonneg_left hAB (show 0 ≤ 2*p by linarith)]

theorem bias_le_modal_mass (ps : List ℝ) (ok : valid ps) : 0 ≤ bias ps ∧ bias ps ≤ modalMass ps := by
  induction ps with
  | nil => simp [bias,modalMass]
  | cons p ps ih =>
    obtain ⟨hp, hu, hs⟩ := ok
    obtain ⟨hb, hbm⟩ := ih hs
    exact ⟨mul_nonneg (by linarith) hb,
      mul_le_mul (by linarith) hbm hb (by linarith)⟩

/-- Mass in C outside the one selected mode, if that mode lies in C. -/
theorem outside_selected_mode (ps : List ℝ) (ok : valid ps) (C : Event)
    (hi : independent ps.length C) :
    mass ps C - (if C (mode ps) then modalMass ps else 0) ≤ 1 - mass ps C := by
  cases h : C (mode ps)
  · simp only [h, Bool.false_eq_true, if_false, sub_zero]
    linarith only [excluding_mode ps ok C hi h]
  · simp only [h, if_true]
    linarith only [independent_mass ps ok C hi, (bias_le_modal_mass ps ok).2]

end
end GSD.B27.IndependentCube
