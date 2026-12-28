import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation

/-! T004: evidence-only reconstruction, and the explicit strict product-bound example. -/
namespace GSD26.EvidencePatch

variable {X A B Z : Type*}

/-- Decoder has the old label and the evidence, but does not see the latent state. -/
def Decodes (old : X → A) (evidence : X → Z) (target : X → B) : Prop :=
  ∃ d : A → Z → B, ∀ x, d (old x) (evidence x) = target x

/-- On unrealized input pairs the decoder may use an arbitrary default output. -/
theorem decodes_iff_joint_fibers [Nonempty B]
    (old : X → A) (evidence : X → Z) (target : X → B) :
    Decodes old evidence target ↔
    ∀ x y, old x = old y → evidence x = evidence y → target x = target y := by
  classical
  constructor
  · rintro ⟨d, hd⟩ x y ho he
    rw [← hd x, ← hd y, ho, he]
  · intro h
    let d (a : A) (z : Z) : B :=
      if w : ∃ x, old x = a ∧ evidence x = z then target (Classical.choose w)
      else Classical.choice inferInstance
    refine ⟨d, fun x => ?_⟩
    have w : ∃ y, old y = old x ∧ evidence y = evidence x := ⟨x, rfl, rfl⟩
    have e := Classical.choose_spec w
    simpa [d, w] using h _ x e.1 e.2

/-- An arbitrary deterministic re-encoding of the evidence cannot fix a fiber collision. -/
theorem collision_survives_message (old : X → A) (evidence : X → Z) (target : X → B)
    {x y : X} (ho : old x = old y) (he : evidence x = evidence y)
    (ht : target x ≠ target y) {M : Type*} (encode : Z → M) :
    ¬ Decodes old (encode ∘ evidence) target := by
  rintro ⟨d, hd⟩
  apply ht
  calc
    target x = d (old x) (encode (evidence x)) := (hd x).symm
    _ = d (old y) (encode (evidence y)) := by rw [ho, he]
    _ = target y := hd y

def toMid : Fin 4 → Fin 3 := ![0, 1, 2, 2]
def toOld : Fin 3 → Bool := ![false, false, true]

def fiberSize {I J : Type*} [Fintype I] [DecidableEq J] (f : I → J) (y : J) : ℕ :=
  (Finset.univ.filter (fun x => f x = y)).card

def SharpSize {I J : Type*} [Fintype I] [DecidableEq J] (f : I → J) (n : ℕ) : Prop :=
  (∀ y, fiberSize f y ≤ n) ∧ ∃ y, fiberSize f y = n

theorem exact_fiber_sizes :
    (fiberSize toOld false, fiberSize toOld true) = (2,1) ∧
    (fiberSize toMid 0, fiberSize toMid 1, fiberSize toMid 2) = (1,1,2) ∧
    (fiberSize (toOld ∘ toMid) false, fiberSize (toOld ∘ toMid) true) = (2,2) := by
  decide

theorem strict_staging :
    SharpSize toOld 2 ∧ SharpSize toMid 2 ∧ SharpSize (toOld ∘ toMid) 2 ∧
      (2 : ℕ) < 2 * 2 := by
  unfold SharpSize
  decide

end GSD26.EvidencePatch
