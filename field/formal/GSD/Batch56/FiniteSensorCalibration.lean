import AbsoluteScoreFloor

namespace GSD.Batch56.FiniteSensorCalibration
open GSD.Batch50.CalibratedPairGate
variable {K : Type*} [LinearOrderedField K]

def affineWeight (s d : K) (plus bit : Bool) : K :=
  if bit = plus then high s d else low s d

def archiveWeight (s p : K) (plus bit : Bool) : K :=
  let q := p/(p-1)
  if bit = plus then 2*s*q/(1+q) else 2*s/(1+q)

theorem archive_weight_affine (s p : K) (hp : 1 < p) (plus bit : Bool) :
    archiveWeight s p plus bit = affineWeight s (1/(2*p-1)) plus bit := by
  have h1 : p-1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : 2*p-1 ≠ 0 := ne_of_gt (by linarith)
  have h : 1 + p/(p-1) = (2*p-1)/(p-1) := by
    field_simp [h1]
    <;> ring
  unfold archiveWeight affineWeight
  dsimp only
  rw [h]
  split_ifs <;> simp only [high,low] <;> field_simp [h1,h2] <;> ring

def mass (s d : K) (plus survives bit : Bool) : K :=
  if survives then affineWeight s d plus bit / 2 else (1-affineWeight s d plus bit) / 2

theorem nonnegative_mass (s d : K) (plus survives bit : Bool)
    (hl : 0 ≤ low s d) (hlh : low s d ≤ high s d) (hh : high s d ≤ 1) :
    0 ≤ mass s d plus survives bit := by
  have h0 : 0 ≤ affineWeight s d plus bit := by
    unfold affineWeight
    split_ifs
    · exact hl.trans hlh
    · exact hl
  have h1 : affineWeight s d plus bit ≤ 1 := by
    unfold affineWeight
    split_ifs
    · exact hh
    · exact hlh.trans hh
  cases survives
  · simpa [mass] using (div_nonneg (sub_nonneg.mpr h1) (by norm_num : (0:K) ≤ 2))
  · simpa [mass] using (div_nonneg h0 (by norm_num : (0:K) ≤ 2))

theorem fair_reading (s d : K) (plus bit : Bool) :
    mass s d plus true bit + mass s d plus false bit = 1/2 := by
  simp [mass] <;> ring

theorem total_mass (s d : K) (plus : Bool) :
    (mass s d plus true false + mass s d plus false false) +
    (mass s d plus true true + mass s d plus false true) = 1 := by
  rw [fair_reading, fair_reading]
  ring

theorem no_refresh_prior (s d : K) (plus : Bool) :
    mass s d plus true false + mass s d plus true true = s := by
  cases plus <;> simp [mass, affineWeight, high, low] <;> ring

theorem no_refresh_posterior (s d : K) (plus bit : Bool) :
    mass s d plus true bit /
      (mass s d plus true bit + mass s d plus false bit) = affineWeight s d plus bit := by
  rw [fair_reading]
  simp [mass] <;> field_simp

theorem scheduled_sensor_table (a p : K) (ha : a ≤ 1/2) (hp : 1 < p) (hr : 1/p ≤ a)
    (plus : Bool) :
    let s := 1-a
    let d := 1/(2*p-1)
    (∀ z b, 0 ≤ mass s d plus z b) ∧
    (∀ b, mass s d plus true b + mass s d plus false b = 1/2) ∧
    ((mass s d plus true false + mass s d plus false false) +
      (mass s d plus true true + mass s d plus false true) = 1) ∧
    (mass s d plus true false + mass s d plus true true = s) ∧
    (∀ b, mass s d plus true b /
      (mass s d plus true b + mass s d plus false b) = archiveWeight s p plus b) := by
  dsimp only
  have w := GSD.Batch54.AbsoluteScoreFloor.window a p (by linarith) hp.le hr
  have hl := (show 0 ≤ 1-2*a by linarith).trans w.1
  exact ⟨fun z b => nonnegative_mass _ _ _ z b hl w.2.1 w.2.2, fair_reading _ _ _,
    total_mass _ _ _, no_refresh_prior _ _ _, fun b =>
      (no_refresh_posterior _ _ _ b).trans (archive_weight_affine _ _ hp plus b).symm⟩

#print axioms archive_weight_affine
#print axioms nonnegative_mass
#print axioms fair_reading
#print axioms total_mass
#print axioms no_refresh_prior
#print axioms no_refresh_posterior
#print axioms scheduled_sensor_table
end GSD.Batch56.FiniteSensorCalibration
