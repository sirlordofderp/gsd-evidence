import Mathlib.LinearAlgebra.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Abel

/-! The visible-index fiber criterion and the algebra of a supplied affine
section. The local score patch and membership in the box are assumptions;
there is no assertion here about polynomial continuation or degree. -/
namespace GSD43.AffineSection

variable {Y Z W T : Type*}

def Fibers (box : Y → Set Z) (p : Y → Z → W) (q : Y → Z → T) : Prop :=
  ∀ y x z, x ∈ box y → z ∈ box y → p y x = p y z → q y x = q y z

theorem migration_iff_fibers [Inhabited T]
    (box : Y → Set Z) (p : Y → Z → W) (q : Y → Z → T) :
    (∃ d : Y → W → T, ∀ y z, z ∈ box y → d y (p y z) = q y z) ↔ Fibers box p q := by
  constructor
  · rintro ⟨d, ok⟩ y x z hx hz eq
    exact (ok y x hx).symm.trans ((congrArg (d y) eq).trans (ok y z hz))
  · intro stable
    classical
    let d (y : Y) (w : W) : T :=
      if h : ∃ x ∈ box y, p y x = w then q y (Classical.choose h) else default
    refine ⟨d, fun y z hz => ?_⟩
    have appears : ∃ x ∈ box y, p y x = p y z := ⟨z,hz,rfl⟩
    exact (dif_pos appears).trans
      (stable y _ z (Classical.choose_spec appears).1 hz (Classical.choose_spec appears).2)

theorem constant_target_of_constant_score (box : Y → Set Z) (p : Y → Z → W) (q : Y → Z → T)
    (stable : Fibers box p q) (y : Y) (x z : Z) (hx : x ∈ box y) (hz : z ∈ box y)
    (constant : ∀ u v, u ∈ box y → v ∈ box y → p y u = p y v) : q y x = q y z :=
  stable y x z hx hz (constant x z hx hz)

section Affine
variable {R V : Type*} [Ring R]
variable [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
variable [AddCommGroup V] [Module R V]

def affineSection (z₀ : Z) (B : V →ₗ[R] Z) (C : V ≃ₗ[R] W) (a : W) (w : W) : Z :=
  z₀ + B (C.symm (w - a))

def sectionCandidate (z₀ : Z) (B : V →ₗ[R] Z) (C : V ≃ₗ[R] W) (a : W)
    (q : Z → T) (w : W) : T :=
  q (affineSection z₀ B C a w)

theorem affine_score_right_inverse_on_patch (p : Z → W) (patch : Set V)
    (z₀ : Z) (B : V →ₗ[R] Z) (C : V ≃ₗ[R] W) (a w : W)
    (slice : ∀ t ∈ patch, p (z₀ + B t) = a + C t)
    (hw : C.symm (w-a) ∈ patch) :
    p (affineSection z₀ B C a w) = w := by
  change p (z₀ + B (C.symm (w-a))) = w
  rw [slice _ hw, C.apply_symm_apply]
  abel

theorem forced_section_candidate_on_box (box : Y → Set Z) (p : Y → Z → W) (q : Y → Z → T)
    (stable : Fibers box p q) (y : Y) (patch : Set V) (z₀ : Z)
    (B : V →ₗ[R] Z) (C : V ≃ₗ[R] W) (a : W)
    (slice_mem : ∀ t ∈ patch, z₀ + B t ∈ box y)
    (slice_score : ∀ t ∈ patch, p y (z₀ + B t) = a + C t)
    (z : Z) (hz : z ∈ box y) (patch_hit : C.symm (p y z - a) ∈ patch) :
    q y z = sectionCandidate z₀ B C a (q y) (p y z) :=
  stable y z _ hz (slice_mem _ patch_hit)
    (affine_score_right_inverse_on_patch (p y) patch z₀ B C a (p y z) slice_score patch_hit).symm

end Affine

end GSD43.AffineSection
