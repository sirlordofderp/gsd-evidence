import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! The separation-depth clauses of the canonical GSD foundational result T003.
The cost belongs to the experiment, not to the pair being separated. -/

namespace GSD19.SeparationDepth

variable {X T V : Type*}

/-- Infimum of the costs of tests returning different answers, ∞ if none can. -/
noncomputable def separationCost (cost : T → ℕ) (answer : T → X → V)
    (x y : X) : WithTop ℕ :=
  sInf {c | ∃ t, answer t x ≠ answer t y ∧ c = (cost t : WithTop ℕ)}

/-- Any test splitting `x,z` splits at least one comparison through `y`. -/
theorem cost_ge_min (cost : T → ℕ) (answer : T → X → V) (x y z : X) :
    min (separationCost cost answer x y) (separationCost cost answer y z) ≤
      separationCost cost answer x z := by
  change _ ≤ sInf {c | ∃ t, answer t x ≠ answer t z ∧ c = (cost t : WithTop ℕ)}
  apply le_sInf
  rintro _ ⟨t, hxz, rfl⟩
  by_cases hxy : answer t x = answer t y
  · have hyz : answer t y ≠ answer t z := fun e => hxz (hxy.trans e)
    exact min_le_of_right_le (sInf_le ⟨t, hyz, rfl⟩)
  · exact min_le_of_left_le (sInf_le ⟨t, hxy, rfl⟩)

theorem cost_eq_top_iff (cost : T → ℕ) (answer : T → X → V) (x y : X) :
    separationCost cost answer x y = ⊤ ↔ ∀ t, answer t x = answer t y := by
  constructor
  · intro h t
    by_contra ht
    have hw : separationCost cost answer x y ≤ (cost t : WithTop ℕ) :=
      sInf_le ⟨t, ht, rfl⟩
    rw [h] at hw
    exact (not_le_of_gt (WithTop.coe_lt_top _)) hw
  · intro h
    apply top_unique
    change ⊤ ≤ sInf {c | ∃ t, answer t x ≠ answer t y ∧ c = (cost t : WithTop ℕ)}
    apply le_sInf
    rintro _ ⟨t, ht, _⟩
    exact False.elim (ht (h t))

/-- If a separator exists, one actually attains this extended-natural infimum. -/
theorem cost_attained (cost : T → ℕ) (answer : T → X → V) (x y : X)
    (h : ∃ t, answer t x ≠ answer t y) :
    ∃ t, answer t x ≠ answer t y ∧ separationCost cost answer x y = (cost t : WithTop ℕ) := by
  let S : Set ℕ := {n | ∃ t, answer t x ≠ answer t y ∧ n = cost t}
  obtain ⟨u, hu⟩ := h
  have hn : S.Nonempty := ⟨cost u, u, hu, rfl⟩
  obtain ⟨t, ht, heq⟩ := Nat.sInf_mem hn
  refine ⟨t, ht, le_antisymm (sInf_le ⟨t, ht, rfl⟩) ?_⟩
  apply le_sInf
  rintro _ ⟨v, hv, rfl⟩
  rw [← heq]
  exact WithTop.coe_le_coe.mpr (Nat.sInf_le (show cost v ∈ S from ⟨v, hv, rfl⟩))

private theorem cost_symm (cost : T → ℕ) (answer : T → X → V) (x y : X) :
    separationCost cost answer x y = separationCost cost answer y x := by
  unfold separationCost
  congr 1
  ext c
  constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, Ne.symm ht, rfl⟩

private noncomputable def dyadic : WithTop ℕ → ℝ :=
  WithTop.recTopCoe 0 (fun n => (1 / 2 : ℝ) ^ n)

private theorem dyadic_nonneg (n : WithTop ℕ) : 0 ≤ dyadic n := by
  cases n using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe n => exact pow_nonneg (by norm_num) n

private theorem dyadic_antitone : Antitone dyadic := by
  intro n m h
  cases n using WithTop.recTopCoe with
  | top =>
    have hm : m = ⊤ := top_unique h
    rw [hm]
  | coe n =>
    cases m using WithTop.recTopCoe with
    | top => exact dyadic_nonneg (n : WithTop ℕ)
    | coe m =>
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (WithTop.coe_le_coe.mp h)

private theorem dyadic_eq_zero_iff (n : WithTop ℕ) : dyadic n = 0 ↔ n = ⊤ := by
  cases n using WithTop.recTopCoe with
  | top => exact iff_of_true rfl rfl
  | coe n =>
    apply iff_of_false _ (WithTop.coe_ne_top : (n : WithTop ℕ) ≠ ⊤)
    exact ne_of_gt (pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n)

variable {A Q : Type*}

private def wordAnswer (step : X → A → X) (read : Q → X → V) (t : List A × Q) (x : X) : V :=
  read t.2 (t.1.foldl step x)

/-- `2^(-b)` with `b` the least separating word length and `2^(-∞) = 0`. -/
noncomputable def wordDistance (step : X → A → X) (read : Q → X → V) (x y : X) : ℝ :=
  dyadic (separationCost (fun t : List A × Q => t.1.length) (wordAnswer step read) x y)

/-- Nonnegativity, zero diagonal, symmetry, and the strong triangle inequality. -/
theorem word_distance_pseudoultrametric (step : X → A → X) (read : Q → X → V)
    (x y z : X) :
    0 ≤ wordDistance step read x y ∧
    wordDistance step read x x = 0 ∧
    wordDistance step read x y = wordDistance step read y x ∧
    wordDistance step read x z ≤ max (wordDistance step read x y) (wordDistance step read y z) := by
  let cost : List A × Q → ℕ := fun t => t.1.length
  let answer := wordAnswer step read
  have hxx : separationCost cost answer x x = ⊤ :=
    (cost_eq_top_iff cost answer x x).mpr (fun _ => rfl)
  refine ⟨dyadic_nonneg _, (dyadic_eq_zero_iff _).mpr hxx,
    congrArg dyadic (cost_symm cost answer x y), ?_⟩
  have h := cost_ge_min cost answer x y z
  by_cases hxy : separationCost cost answer x y ≤ separationCost cost answer y z
  · rw [min_eq_left hxy] at h
    exact (dyadic_antitone h).trans (le_max_left _ _)
  · rw [min_eq_right (le_of_not_ge hxy)] at h
    exact (dyadic_antitone h).trans (le_max_right _ _)

/-- Zero distance is exactly agreement after every word with every terminal readout. -/
theorem word_distance_eq_zero_iff (step : X → A → X) (read : Q → X → V) (x y : X) :
    wordDistance step read x y = 0 ↔
      ∀ (w : List A) (q : Q), read q (w.foldl step x) = read q (w.foldl step y) := by
  unfold wordDistance
  rw [dyadic_eq_zero_iff, cost_eq_top_iff]
  exact ⟨fun h w q => h (w, q), fun h t => h t.1 t.2⟩

end GSD19.SeparationDepth
