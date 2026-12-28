import AtlasB31HiddenCycle

/-! Two marked channels versus one symmetric channel. The finite trajectory equations
are about specified density factors on the three-site ring, not construction of
a law on an infinite path space. Physical calibration is a separate premise. -/
namespace GSD35.ParallelChannels
noncomputable section
open GSD31.HiddenCycle
open scoped BigOperators

abbrev Rate := Site → Site → ℝ

def single : Rate := jump 1 1
def leftChannel : Rate := jump (3/4) (1/4)
def rightChannel : Rate := jump (1/4) (3/4)
def merged (i j : Site) : ℝ := leftChannel i j + rightChannel i j

/-- Forgetting the mark gives the same individual rate on *each* directed edge. -/
theorem aggregate_rates : merged = single := by
  funext i j
  cases i <;> cases j <;> norm_num [merged, single, leftChannel, rightChannel, jump]

theorem generator_agreement (f : Site → ℝ) (i : Site) :
    generator (3/4) (1/4) f i + generator (1/4) (3/4) f i = generator 1 1 f i := by
  cases i <;> simp only [generator, sum3, jump] <;> ring

/-- Each true channel has nonnegative rates; the common uniform stationary
weights annihilate the single generator and the sum of the channel generators. -/
theorem stationary_models :
    (∀ i j, 0 ≤ leftChannel i j ∧ 0 ≤ rightChannel i j) ∧ sum3 π = 1 ∧
    (∀ f, sum3 (fun i => π i * generator 1 1 f i) = 0) ∧
    (∀ f, sum3 (fun i => π i *
      (generator (3/4) (1/4) f i + generator (1/4) (3/4) f i)) = 0) := by
  obtain ⟨_, hm, hs⟩ := stationary 1 1 (by norm_num) (by norm_num)
  exact ⟨fun i j => ⟨(stationary (3/4) (1/4) (by norm_num) (by norm_num)).1 i j,
    (stationary (1/4) (3/4) (by norm_num) (by norm_num)).1 i j⟩, hm, hs,
    fun f => by simpa only [generator_agreement] using hs f⟩

/-- Total escape rate, including the zero diagonal. -/
def escape (r : Rate) (i : Site) := sum3 (r i)

theorem escape_rates (i : Site) : escape single i = 2 ∧ escape merged i = 2 := by
  rw [aggregate_rates]
  cases i <;> norm_num [escape, single, sum3, jump]

def waitFactor (r : Rate) (i : Site) (t : ℝ) := Real.exp (-(escape r i) * t)

inductive Record where
  | step (dt : ℝ) (dest : Site)
  | reset (dt : ℝ) (dest : Site) (kernel : Site → Site → ℝ)

/-- A record lists site jumps and prespecified interventions, with a final
no-jump interval. Interpret only nonnegative durations and valid reset kernels
as density data. The induction proves a stronger algebraic identity. -/
def siteDensity (tail : ℝ) : List Record → Site → ℝ
  | [], i => waitFactor single i tail
  | .step t j :: xs, i =>
      waitFactor single i t * (single i j * siteDensity tail xs j)
  | .reset t j k :: xs, i =>
      waitFactor single i t * (k i j * siteDensity tail xs j)

/-- Branch on the two marks of each true jump, without marking interventions.
The escape factor uses the *total* escape rate across both channels, and the
kernel of an intervention is independent of the previous channel marks. -/
def sumMarkedDensity (tail : ℝ) : List Record → Site → ℝ
  | [], i => waitFactor merged i tail
  | .step t j :: xs, i =>
      waitFactor merged i t * (leftChannel i j * sumMarkedDensity tail xs j +
        rightChannel i j * sumMarkedDensity tail xs j)
  | .reset t j k :: xs, i =>
      waitFactor merged i t * (k i j * sumMarkedDensity tail xs j)

theorem finite_record_agreement (tail : ℝ) (record : List Record) (i : Site) :
    sumMarkedDensity tail record i = siteDensity tail record i := by
  induction record generalizing i with
  | nil => simp [sumMarkedDensity, siteDensity, aggregate_rates]
  | cons e xs ih =>
    cases e with
    | step t j =>
      have he : leftChannel i j + rightChannel i j = single i j :=
        congrFun (congrFun aggregate_rates i) j
      simp only [sumMarkedDensity, siteDensity, ih, ← add_mul, he, aggregate_rates]
    | reset t j k => simp only [sumMarkedDensity, siteDensity, ih, aggregate_rates]

/-- Original three-edge formula uses both orientations with the actual uniform
weights. Applying it separately to the two marks retains the excess flux. -/
theorem marked_vs_site_logsum :
    edgeLogSum 1 1 = 0 ∧
    edgeLogSum (3/4) (1/4) + edgeLogSum (1/4) (3/4) = Real.log 3 := by
  rw [imbalance 1 1 (by norm_num) (by norm_num),
    imbalance (3/4) (1/4) (by norm_num) (by norm_num),
    imbalance (1/4) (3/4) (by norm_num) (by norm_num)]
  have h : Real.log ((1:ℝ)/3) = -Real.log 3 := by simp [one_div]
  norm_num [h]
  ring

/-- For n homogeneous edges, each oriented edge has stationary forward and
backward flux a/n and b/n. No dynamics on an arbitrary n-ring are constructed. -/
def uniformFluxSum (n : ℕ) (a b : ℝ) :=
  ∑ _e : Fin n, (a / (n:ℝ) - b / n) * Real.log (a / b)

theorem uniform_flux_cancellation (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    uniformFluxSum n a b = (a - b) * Real.log (a/b) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [uniformFluxSum, nsmul_eq_mul]
  field_simp

theorem homogeneous_calibration (n : ℕ) (hn : 3 ≤ n) :
    uniformFluxSum n 1 1 = 0 ∧
      uniformFluxSum n (3/4) (1/4) + uniformFluxSum n (1/4) (3/4) = Real.log 3 := by
  have hp : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
  simpa only [uniform_flux_cancellation n hp, imbalance 1 1 (by norm_num) (by norm_num),
    imbalance (3/4) (1/4) (by norm_num) (by norm_num),
    imbalance (1/4) (3/4) (by norm_num) (by norm_num)] using marked_vs_site_logsum

/-- Conditional dimensional conversion, not a derivation of the thermal law
from jump data. The two hypotheses on bath powers supply the calibration. -/
theorem conditional_bath_powers (n : ℕ) (hn : 3 ≤ n) (kB T heatA heatB : ℝ)
    (hk : 0 < kB) (hT : 0 < T)
    (hA : heatA = kB * T * uniformFluxSum n 1 1)
    (hB : heatB = kB * T * (uniformFluxSum n (3/4) (1/4) +
      uniformFluxSum n (1/4) (3/4))) :
    heatA = 0 ∧ heatB = kB * T * Real.log 3 ∧ 0 < heatB := by
  obtain ⟨hs, hm⟩ := homogeneous_calibration n hn
  rw [hs, mul_zero] at hA
  rw [hm] at hB
  exact ⟨hA, hB, hB ▸ mul_pos (mul_pos hk hT) (Real.log_pos (by norm_num))⟩

end
end GSD35.ParallelChannels
