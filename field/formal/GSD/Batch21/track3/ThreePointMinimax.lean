import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GSD.B21.ThreePointMinimax

/-- Any deterministic scalar decoder has the same output on two equal
observations. A common uniform error budget bounds half the target gap. -/
theorem common_observation_lower {X O : Type*} (obs : X → O) (g : X → ℝ)
    (d : O → ℝ) (x y : X) (h : obs x = obs y) (e : ℝ)
    (hx : |d (obs x) - g x| ≤ e) (hy : |d (obs y) - g y| ≤ e) :
    |g x - g y| / 2 ≤ e := by
  rw [h] at hx
  rcases abs_le.mp hx with ⟨a,b⟩
  rcases abs_le.mp hy with ⟨c,f⟩
  apply (div_le_iff (show (0:ℝ) < 2 by norm_num)).mpr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Noisy
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]

/-- A scalar error contract allows *any* decoder and only the declared set
of noise values. -/
def NoiseBudget (K : Set V) (Z : Set W) (A : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] ℝ)
    (d : W → ℝ) (e : ℝ) : Prop :=
  ∀ x ∈ K, ∀ z ∈ Z, |d (A x + z) - g x| ≤ e

/-- The two prior points c±u can be given opposite admissible noise and
then have a common observed midpoint; their half-gap bounds every budget. -/
theorem symmetric_noise_lower (K : Set V) (Z : Set W)
    (A : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] ℝ) (d : W → ℝ) (e : ℝ) (c u : V)
    (hp : c+u ∈ K) (hm : c-u ∈ K) (hz : A u ∈ Z)
    (sym : ∀ z ∈ Z, -z ∈ Z) (budget : NoiseBudget K Z A g d e) :
    |g u| ≤ e := by
  have h1 := budget (c+u) hp (-(A u)) (sym _ hz)
  have h2 := budget (c-u) hm (A u) hz
  simp only [map_add, map_sub, add_neg_cancel_right, sub_add_cancel] at h1 h2
  rcases abs_le.mp h1 with ⟨a,b⟩
  rcases abs_le.mp h2 with ⟨f,k⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- An affine decoder centered on the upper/lower target residual bounds
pays half their spread plus the bound for the linear noise readout. -/
theorem affine_noise_upper (K : Set V) (Z : Set W)
    (A : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] ℝ) (b : W →ₗ[ℝ] ℝ) (l h ρ : ℝ)
    (hr : ∀ x ∈ K, l ≤ g x - b (A x) ∧ g x - b (A x) ≤ h)
    (hn : ∀ z ∈ Z, |b z| ≤ ρ) :
    NoiseBudget K Z A g (fun y => b y + (l+h)/2) ((h-l)/2+ρ) := by
  intro x hx z hz
  rcases hr x hx with ⟨hl,hh⟩
  rcases abs_le.mp (hn z hz) with ⟨h1,h2⟩
  simp only [map_add]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Noisy

def Three (x : ℝ) := x = -1 ∨ x = 0 ∨ x = 1
def UniformError (d : ℝ → ℝ) (e : ℝ) := ∀ x, Three x → |d x - x^2| ≤ e

theorem nonlinear_exact : UniformError (fun x => x^2) 0 := by
  intro x _
  simp

theorem affine_error_lower (a b e : ℝ) (h : UniformError (fun x => a*x+b) e) :
    1/2 ≤ e := by
  have hm := (abs_le.mp (h (-1) (Or.inl rfl))).1
  have hp := (abs_le.mp (h 1 (Or.inr (Or.inr rfl)))).1
  have hz := (abs_le.mp (h 0 (Or.inr (Or.inl rfl)))).2
  norm_num at hm hp hz
  linarith

theorem constant_attains : UniformError (fun _ => (1:ℝ)/2) (1/2) := by
  intro x h
  rcases h with rfl | rfl | rfl <;> apply abs_le.mpr <;> norm_num

theorem affine_budget_iff (e : ℝ) :
    (∃ a b : ℝ, UniformError (fun x => a*x+b) e) ↔ 1/2 ≤ e := by
  constructor
  · rintro ⟨a,b,h⟩; exact affine_error_lower a b e h
  · intro h; refine ⟨0,1/2,?_⟩
    intro x hx
    simpa using (constant_attains x hx).trans h

end GSD.B21.ThreePointMinimax
