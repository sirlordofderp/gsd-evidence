import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! BRG-044, line 119 of the v0.1.0 Structural Dependency Atlas.
Time is a proof index, not a readout or transition input. A phase is in turns:
one full turn is zero in AddCircle 1. All finite grid sizes are positive. -/
namespace GSD31.CenteredRotation

noncomputable section

abbrev Turns := AddCircle (1 : ℝ)

def label {m : ℕ} (hm : 0 < m) (z : ℤ) : Fin m :=
  ⟨(z % (m : ℤ)).toNat, by
    have h₀ := Int.emod_nonneg z (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne')
    have h₁ := Int.emod_lt_of_pos z (show 0 < (m : ℤ) by exact_mod_cast hm)
    have hcast := Int.toNat_of_nonneg h₀
    exact_mod_cast (show ((z % (m : ℤ)).toNat : ℤ) < (m : ℤ) from hcast.symm ▸ h₁)⟩

def tick {m : ℕ} (hm : 0 < m) (k : ℤ) (s : Fin m) : Fin m :=
  label hm ((s.val : ℤ) + k)

def read {m : ℕ} (s : Fin m) : Turns := ((s.val : ℝ) / m : ℝ)

def nearest (m : ℕ) (y : ℝ) : ℤ := round ((m : ℝ) * y)

theorem nearest_grid {m : ℕ} (hm : 0 < m) (y : ℝ) :
    |y - (nearest m y : ℝ) / m| ≤ 1 / (2 * m) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := abs_sub_round ((m : ℝ) * y)
  calc
    _ = |(m : ℝ)*y - ↑(nearest m y)| / (m : ℝ) := by
      rw [← abs_of_pos hp, ← abs_div, abs_of_pos hp]
      congr 1
      field_simp
      ring
    _ ≤ (1 / 2) / (m : ℝ) := (div_le_div_right hp).2 h
    _ = _ := by ring

theorem periodic_initial_label {m : ℕ} (hm : 0 < m) (y : ℝ) (w : ℤ) :
    label hm (nearest m (y + w)) = label hm (nearest m y) := by
  have he : (m : ℝ) * (y + w) = (m : ℝ) * y + ((w * (m : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  apply Fin.ext
  simp only [label, nearest, he, round_add_int, Int.add_mul_emod_self]

theorem tick_label {m : ℕ} (hm : 0 < m) (k z : ℤ) :
    tick hm k (label hm z) = label hm (z + k) := by
  have h₀ := Int.emod_nonneg z (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne')
  apply Fin.ext
  simp only [tick, label, Int.toNat_of_nonneg h₀, Int.emod_add_emod]

theorem ticks {m : ℕ} (hm : 0 < m) (k z : ℤ) (t : ℕ) :
    (tick hm k)^[t] (label hm z) = label hm (z + (t : ℤ) * k) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, tick_label]; congr 1; push_cast; ring

/-- Reducing the integer counter modulo m changes its real lift by an
integer number of turns. No comparison across a branch cut is assumed. -/
theorem read_label {m : ℕ} (hm : 0 < m) (z : ℤ) :
    read (label hm z) = ((z : ℝ) / m : ℝ) := by
  have h₀ := Int.emod_nonneg z (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne')
  have hp : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : (↑(z % (m : ℤ)) : ℝ) + (m : ℝ) * ↑(z / (m : ℤ)) = (z : ℝ) := by
    exact_mod_cast Int.emod_add_ediv z (m : ℤ)
  have e : (z : ℝ) / m - (↑(z % (m : ℤ)) : ℝ) / m = ↑(z / (m : ℤ)) := by
    field_simp
    linarith
  have hc : (((z : ℝ) / m - (↑(z % (m : ℤ)) : ℝ) / m : ℝ) : Turns) = 0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨z / (m : ℤ), by rw [e]; simp⟩
  have hv : (((label hm z).val : ℕ) : ℝ) = (↑(z % (m : ℤ)) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h₀
  symm
  unfold read
  rw [hv]
  exact sub_eq_zero.mp (by simpa only [AddCircle.coe_sub] using hc)

theorem centered_bound {m H t : ℕ} (hm : 0 < m) (ht : t ≤ H) (x α β : ℝ) :
    let z := nearest m (x + H * (α - β) / 2)
    |(x + t * α) - ((z : ℝ) / m + t * β)| ≤ 1 / (2 * m) + H * |α - β| / 2 := by
  dsimp only
  let y := x + (H : ℝ) * (α - β) / 2
  have hₜ : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast ht
  have h₀ : 0 ≤ (t : ℝ) := by positivity
  have htime : |(t : ℝ) - H / 2| ≤ (H : ℝ) / 2 := abs_le.mpr ⟨by linarith only [h₀], by linarith only [hₜ]⟩
  have hc := mul_le_mul_of_nonneg_right htime (abs_nonneg (α - β))
  calc
    _ = |(y - (nearest m y : ℝ)/m) + ((t : ℝ) - H / 2) * (α - β)| := by dsimp [y]; ring_nf
    _ ≤ |y - (nearest m y : ℝ) / m| + |((t : ℝ) - H / 2) * (α - β)| := abs_add _ _
    _ ≤ _ := by rw [abs_mul]; linarith [nearest_grid hm y]

/-- Exact finite-horizon upper construction for any real angle, including irrational
angles, with a signed numerator p and a denominator q dividing the supplied m. -/
theorem autonomous_grid {m q H : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m)
    (p : ℤ) (α : ℝ) :
    ∃ step : Fin m → Fin m, ∀ x : ℝ, ∃ s : Fin m, ∀ t : ℕ, t ≤ H →
      dist (((x + t * α : ℝ)) : Turns) (read (step^[t] s)) ≤
        1 / (2 * m) + H * |α - (p : ℝ) / q| / 2 := by
  obtain ⟨c, hc⟩ := hd
  let k := (c : ℤ) * p
  let β := (p : ℝ) / q
  have hp : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmc : (m : ℝ) = (q : ℝ) * (c : ℝ) := by exact_mod_cast hc
  have hk : (k : ℝ) = (m : ℝ) * β := by dsimp [k, β]; push_cast; rw [hmc]; field_simp; ring
  refine ⟨tick hm k, fun x => ?_⟩
  let z := nearest m (x + H * (α - β) / 2)
  refine ⟨label hm z, fun t ht => ?_⟩
  rw [ticks, read_label]
  have e : ((z + (t : ℤ) * k : ℤ) : ℝ) / m = (z : ℝ)/m + t * β := by
    push_cast
    rw [hk]
    field_simp
    ring
  rw [e, dist_eq_norm, ← AddCircle.coe_sub]
  exact (quotient_norm_mk_le' _ _).trans
    (by simpa only [Real.norm_eq_abs] using centered_bound hm ht x α β)

theorem eligible_grid {q : ℕ} (hq : 0 < q) (r : ℝ) :
    ∃ m : ℕ, 0 < m ∧ q ∣ m ∧ 1 / r ≤ (m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  refine ⟨q * (n+1), Nat.mul_pos hq (Nat.succ_pos n), ⟨n+1, rfl⟩, ?_⟩
  have h : n ≤ q * (n+1) := by
    calc
      n ≤ n+1 := Nat.le_succ n
      _ = 1*(n+1) := by simp
      _ ≤ q*(n+1) := Nat.mul_le_mul_right _ hq
  exact hn.le.trans (by exact_mod_cast h)

theorem epsilon_budget {m q H : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m)
    (p : ℤ) (α ε : ℝ) (hr : 0 < 2 * ε - H * |α - (p : ℝ)/q|)
    (hsize : 1 / (2 * ε - H * |α - (p : ℝ)/q|) ≤ m) :
    ∃ step : Fin m → Fin m, ∀ x : ℝ, ∃ s : Fin m, ∀ t : ℕ, t ≤ H →
      dist (((x + t * α : ℝ)) : Turns) (read (step^[t] s)) ≤ ε := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden := (div_le_iff hr).mp hsize
  have hrec : 1 / (m : ℝ) ≤ 2 * ε - H * |α - (p : ℝ)/q| :=
    (div_le_iff hp).mpr (by linarith only [hden, mul_comm (m : ℝ) (2*ε - H*|α-(p : ℝ)/q|)])
  obtain ⟨step, hs⟩ := autonomous_grid hm hq hd p α (H := H)
  refine ⟨step, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hs x
  refine ⟨s, fun t ht => (hs t ht).trans ?_⟩
  rw [show 1 / (2 * (m : ℝ)) = (1 / (m : ℝ)) / 2 by ring]
  linarith

end
end GSD31.CenteredRotation
