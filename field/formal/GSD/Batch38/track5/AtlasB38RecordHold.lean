import AtlasB32TwoStateHold
import AtlasB36SupportWaiting
import Mathlib.Probability.Distributions.Uniform

/-! MS-010: isolated symmetric bit hold, accessibility and persistence.
Neither mathematics block supplies a physical calibration or energy law. -/
namespace GSD38.RecordHold
open MeasureTheory Set
open scoped ENNReal
open GSD32.TwoStateHold
open GSD36.SupportWaiting

noncomputable def holdError (k t : ℝ) : ℝ := (1 - Real.exp (-2*k*t))/2

private theorem error_perfect (k t : ℝ) : error k 0 t = holdError k t := by
  unfold error holdError
  ring

theorem curve_from_symmetric_flux (k : ℝ) :
    holdError k 0 = 0 ∧
    (∀ t, HasDerivAt (holdError k) (forward k (holdError k t) true) t) := by
  have h : holdError k = error k 0 := funext fun t => (error_perfect k t).symm
  constructor
  · rw [h]; exact (explicit_solution k 0).1
  · intro t
    rw [h, (forward_equation_flux k (error k 0 t)).2.2.2.2.2.1]
    exact (explicit_solution k 0).2 t

/-- Either prepared bit is compared with its own fixed reference, so the
mismatch starts at zero in both experiments. -/
theorem both_preparations (k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) (e : Bool → ℝ → ℝ)
    (h0 : ∀ b, e b 0 = 0) (hc : ∀ b, ContinuousOn (e b) (Icc 0 t))
    (hd : ∀ b s, s ∈ Ioo 0 t → HasDerivAt (e b) (forward k (e b s) true) s) :
    (∀ b, e b t = holdError k t ∧ e b t ∈ Icc (0:ℝ) 1) ∧ e false t = e true t := by
  have h (b : Bool) : e b t = holdError k t := by
    have hdot s hs : HasDerivAt (e b) (flux k (e b s)) s := by
      rw [← (forward_equation_flux k (e b s)).2.2.2.2.2.1]
      exact hd b s hs
    rw [unique_solution ht (hc b) hdot, h0 b, error_perfect]
  refine ⟨fun b => ⟨h b, ?_⟩, (h false).trans (h true).symm⟩
  rw [h b, ← error_perfect]
  exact error_probability hk ht (by norm_num)

theorem stationary_law_hides_hold_rate {k K t : ℝ}
    (hk : 0 < k) (hK : 0 < K) (hne : k ≠ K) (ht : 0 < t) :
    (∀ e, flux k e = 0 ↔ e = 1/2) ∧
    (∀ e, flux K e = 0 ↔ e = 1/2) ∧ holdError k t ≠ holdError K t := by
  refine ⟨fun e => unique_equilibrium (e := e) hk,
    fun e => unique_equilibrium (e := e) hK, ?_⟩
  rw [← error_perfect, ← error_perfect]
  intro he
  rcases (equal_error_iff k K 0 t).1 he with h | h | h
  · exact hne h
  · norm_num at h
  · exact ht.ne' h

noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

theorem coin_each_half (b : Bool) : coin {b} = 1/2 := by
  rw [coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.div_eq_inv_mul, mul_one]
  rfl

def fairStep (b : Bool) : Phase → Phase
  | .waiting => if b then .target else .gone
  | .target => .target
  | .gone => .gone

def fairPath (b : Bool) : ℕ → Phase
  | 0 => .waiting
  | n+1 => fairStep b (fairPath b n)

theorem fair_branch_absorbs (b : Bool) (n : ℕ) :
    fairStep b .target = .target ∧ fairStep b .gone = .gone ∧
    fairPath b (n+1) = (if b then .target else .gone) := by
  refine ⟨rfl,rfl,?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change fairStep b (fairPath b (n+1)) = _
    rw [ih]
    cases b <;> rfl

theorem fair_eventual_hit_half :
    coin {b | ∃ n, fairPath b n = .target} = 1/2 ∧
    coin {b | ∃ n, fairPath b n = .gone} = 1/2 := by
  have ha : {b | ∃ n, fairPath b n = .target} = ({true} : Set Bool) := by
    ext b
    constructor
    · rintro ⟨n,h⟩
      cases n with
      | zero => cases h
      | succ n =>
        rw [(fair_branch_absorbs b n).2.2] at h
        cases b <;> simp_all
    · intro h
      have hb : b = true := h
      subst b
      exact ⟨1,rfl⟩
  have hb : {b | ∃ n, fairPath b n = .gone} = ({false} : Set Bool) := by
    ext b
    constructor
    · rintro ⟨n,h⟩
      cases n with
      | zero => cases h
      | succ n =>
        rw [(fair_branch_absorbs b n).2.2] at h
        cases b <;> simp_all
    · intro h
      have he : b = false := h
      subst b
      exact ⟨1,rfl⟩
  rw [ha,hb,coin_each_half,coin_each_half]
  exact ⟨rfl,rfl⟩

/-- A deterministic law independent of the sample: one forced successful
step, then immediate irreversible exit, as in the archived leaky model. -/
def transientPath (n : ℕ) : Phase := follow false (List.replicate n true) .waiting

theorem deterministic_visit_not_persistence :
    transientPath 0 = .waiting ∧ transientPath 1 = .target ∧
    (∀ n, transientPath (n+2) = .gone) ∧
    coin { _b : Bool | ∃ n, transientPath n = .target} = 1 := by
  refine ⟨rfl,(entry_without_persistence true []).1,?_ ,?_⟩
  · intro n
    exact (entry_without_persistence true (List.replicate n true)).2.2
  · have hu : { _b : Bool | ∃ n, transientPath n = .target} = Set.univ := by
      ext b
      constructor
      · intro _; trivial
      · intro _; exact ⟨1,(entry_without_persistence true []).1⟩
    rw [hu]
    exact @measure_univ _ _ coin (PMF.toMeasure.isProbabilityMeasure (PMF.uniformOfFintype Bool))

/-- The same instantaneous state is compatible with opposite later responses. -/
theorem same_occupancy_opposite_continuation :
    fairPath true 1 = transientPath 1 ∧
    fairPath true 2 = .target ∧ transientPath 2 = .gone := by
  exact ⟨rfl, (fair_branch_absorbs true 1).2.2,
    (entry_without_persistence true []).2.2⟩

end GSD38.RecordHold
