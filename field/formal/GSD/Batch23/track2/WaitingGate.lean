import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed

namespace GSD23.WaitingGate

open Filter
open scoped Topology

/-- Probability of having exited by the horizon, conditional on entering the gate. -/
noncomputable def exited (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1-p) + p * exited p n

/-- Conditional mean of the number of visited ticks, truncated at the horizon. -/
noncomputable def visits (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + p * visits p n

theorem exact_finite_gate (p : ℝ) (hp : p < 1) (n : ℕ) :
    exited p n = 1-p^n ∧ visits p n = (1-p^n)/(1-p) := by
  have h : 1-p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  induction n with
  | zero => norm_num [exited, visits]
  | succ n ih =>
    rw [exited, visits, ih.1, ih.2, pow_succ]
    constructor
    · ring
    · field_simp [h]
      ring

/-- With return chance p<1, all arriving mass w eventually reaches the
same terminal. Its added asymptotic mean delay is w/(1-p). -/
theorem exit_mass_and_delay (p w : ℝ) (h0 : 0 ≤ p) (h1 : p < 1) :
    Tendsto (fun n => w * exited p n) atTop (𝓝 w) ∧
    Tendsto (fun n => w * visits p n) atTop (𝓝 (w/(1-p))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := p) (by rwa [abs_of_nonneg h0])
  have hg := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  constructor
  · have he : (fun n => w * exited p n) = (fun n => w * (1-p^n)) :=
      funext (fun n => congrArg (fun y => w*y) (exact_finite_gate p h1 n).1)
    rw [he]
    simpa using (tendsto_const_nhds (x := w)).mul hg
  · have he : (fun n => w * visits p n) = (fun n => w * ((1-p^n)/(1-p))) :=
      funext (fun n => congrArg (fun y => w*y) (exact_finite_gate p h1 n).2)
    rw [he]
    have hd := hg.mul (tendsto_const_nhds (x := (1-p)⁻¹))
    simpa [div_eq_mul_inv, mul_assoc] using (tendsto_const_nhds (x := w)).mul hd

/-- Gate with no feedback adds exactly the baseline one-visit cost;
positive feedback makes the added cost strictly larger. -/
theorem penalty_at_and_above_bound (w d p : ℝ) (hw : 0 < w) (hd : 0 < d)
    (h0 : 0 ≤ p) (h1 : p < 1) :
    w*d ≤ (w*d)/(1-p) ∧ ((w*d)/(1-p) = w*d ↔ p = 0) := by
  have hb : 0 < w*d := mul_pos hw hd
  have hp : 0 < 1-p := sub_pos.mpr h1
  constructor
  · apply (le_div_iff hp).mpr
    nlinarith [mul_nonneg h0 hb.le]
  · constructor
    · intro heq
      have he := (div_eq_iff hp.ne').mp heq
      have hz : (w*d)*p = 0 := by linarith [he]
      exact (mul_eq_zero.mp hz).resolve_left hb.ne'
    · rintro rfl
      simp

/-- Positive feedback still allows any prescribed additive slack over one
visit at the probability-weighted source. w is the mass arriving at the gate. -/
theorem weak_loop_sharpness (w d s : ℝ) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ w*d < (w*d)/(1-p) ∧ (w*d)/(1-p) < w*d+s := by
  let k := w*d
  have hk : 0 < k := mul_pos hw hd
  have hden : 0 < k + s/2 := by linarith
  let p := (s/2)/(k+s/2)
  have hp0 : 0 < p := div_pos (by linarith) hden
  have hp1 : p < 1 := (div_lt_iff hden).mpr (by linarith)
  have hq : 0 < 1-p := sub_pos.mpr hp1
  have he : k/(1-p) = k+s/2 := by
    apply (div_eq_iff hq.ne').mpr
    dsimp [p]
    field_simp [hden.ne']
    ring
  exact ⟨p, hp0, hp1, by change k < k/(1-p); rw [he]; linarith,
    by change k/(1-p) < k+s; rw [he]; linarith⟩

end GSD23.WaitingGate
