import Mathlib.Data.Fintype.Prod
import MathlibPartialStableCover
import MathlibFloorLaw

namespace UCFH.JointStableCover

open UCFH.PartialStableCover

variable {X A Q O₁ O₂ L₁ L₂ : Type*}

def jointlyAllowed (allow₁ : X → Q → O₁ → Prop) (allow₂ : X → Q → O₂ → Prop)
    (x : X) (q : Q) (answer : O₁ × O₂) : Prop :=
  allow₁ x q answer.1 ∧ allow₂ x q answer.2

def productCover {step : A → X → Option X}
    {allow₁ : X → Q → O₁ → Prop} {allow₂ : X → Q → O₂ → Prop}
    (C₁ : Cover step allow₁ L₁) (C₂ : Cover step allow₂ L₂) :
    Cover step (jointlyAllowed allow₁ allow₂) (L₁ × L₂) where
  cell := fun s => C₁.cell s.1 ∩ C₂.cell s.2
  covers := by
    intro x
    rcases C₁.covers x with ⟨l₁,h₁⟩
    rcases C₂.covers x with ⟨l₂,h₂⟩
    exact ⟨(l₁,l₂), h₁,h₂⟩
  update := fun a s => (C₁.update a s.1, C₂.update a s.2)
  reply := fun q s => (C₁.reply q s.1, C₂.reply q s.2)
  stable := by
    intro a s x y hx hy
    exact ⟨C₁.stable a s.1 x y hx.1 hy, C₂.stable a s.2 x y hx.2 hy⟩
  locally_correct := by
    intro s x hx q
    exact ⟨C₁.locally_correct s.1 x hx.1 q, C₂.locally_correct s.2 x hx.2 q⟩

theorem product_partial_engines {step : A → X → Option X}
    {allow₁ : X → Q → O₁ → Prop} {allow₂ : X → Q → O₂ → Prop}
    (E₁ : Engine step allow₁ L₁) (E₂ : Engine step allow₂ L₂) :
    Nonempty (Engine step (jointlyAllowed allow₁ allow₂) (L₁ × L₂)) :=
  ⟨toEngine (productCover (toCover E₁) (toCover E₂))⟩

theorem joint_reply_projection_left {step : A → X → Option X}
    {allow₁ : X → Q → O₁ → Prop} {allow₂ : X → Q → O₂ → Prop}
    (C : Cover step (jointlyAllowed allow₁ allow₂) L₁) :
    Nonempty (Cover step allow₁ L₁) :=
  ⟨⟨C.cell, C.covers, C.update, (fun q l => (C.reply q l).1), C.stable,
    fun l x h q => (C.locally_correct l x h q).1⟩⟩

#print axioms productCover
#print axioms product_partial_engines
#print axioms joint_reply_projection_left

end UCFH.JointStableCover

namespace UCFH.ExactSharedComposition

open UCFH.Operational UCFH.OperationalMinimum UCFH.FloorLaw

variable {S A Q₁ Q₂ O : Type*}

abbrev WorldStep (S A : Type*) := A → S → S

def leftProjection (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O) :
    QState (unionBank step f g) → QState (bank step f) :=
  project (unionBank step f g) id Sum.inl

def rightProjection (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O) :
    QState (unionBank step f g) → QState (bank step g) :=
  project (unionBank step f g) id Sum.inr

def pairProjection (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O) :
    QState (unionBank step f g) → QState (bank step f) × QState (bank step g) :=
  fun s => (leftProjection step f g s, rightProjection step f g s)

theorem pairProjection_enc (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O) (x : S) :
    pairProjection step f g (qEncode (unionBank step f g) x) =
      (qEncode (bank step f) x, qEncode (bank step g) x) := rfl

theorem pairProjection_injective (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O) :
    Function.Injective (pairProjection step f g) := by
  intro s t h
  rcases qEncode_surjective (unionBank step f g) s with ⟨x,rfl⟩
  rcases qEncode_surjective (unionBank step f g) t with ⟨y,rfl⟩
  rw [pairProjection_enc, pairProjection_enc] at h
  have hf := (qEncode_eq_iff (bank step f) x y).mp (congrArg Prod.fst h)
  have hg := (qEncode_eq_iff (bank step g) x y).mp (congrArg Prod.snd h)
  exact (qEncode_eq_iff _ x y).mpr ((bank_union_iff step f g x y).mpr ⟨hf,hg⟩)

def compatible (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O)
    (s : QState (bank step f) × QState (bank step g)) : Prop :=
  ∃ x, qEncode (bank step f) x = s.1 ∧ qEncode (bank step g) x = s.2

def toCompatible (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O)
    (t : QState (unionBank step f g)) :
    {s : QState (bank step f) × QState (bank step g) // compatible step f g s} :=
  ⟨pairProjection step f g t, by
    rcases qEncode_surjective (unionBank step f g) t with ⟨x,rfl⟩
    exact ⟨x,rfl,rfl⟩⟩

noncomputable def jointEquivCompatible (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O) :
    QState (unionBank step f g) ≃
      {s : QState (bank step f) × QState (bank step g) // compatible step f g s} :=
  Equiv.ofBijective (toCompatible step f g) (by
    constructor
    · intro s t h
      exact pairProjection_injective step f g (congrArg Subtype.val h)
    · rintro ⟨⟨s,t⟩,⟨x,hf,hg⟩⟩
      refine ⟨qEncode (unionBank step f g) x, ?_⟩
      apply Subtype.ext
      exact Prod.ext hf hg)

theorem pairProjection_step (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O)
    (a : A) (s : QState (unionBank step f g)) :
    pairProjection step f g (qStep (unionBank step f g) a s) =
      (qStep (bank step f) a (leftProjection step f g s),
        qStep (bank step g) a (rightProjection step f g s)) := by
  rcases qEncode_surjective (unionBank step f g) s with ⟨x,rfl⟩
  rfl

theorem joint_card_le_product (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O)
    [Fintype (QState (unionBank step f g))] [Fintype (QState (bank step f))]
    [Fintype (QState (bank step g))] :
    Fintype.card (QState (unionBank step f g)) ≤
      Fintype.card (QState (bank step f)) * Fintype.card (QState (bank step g)) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective _ (pairProjection_injective step f g)

theorem product_saturation_iff (step : WorldStep S A) (f : Q₁ → S → O) (g : Q₂ → S → O)
    [Fintype (QState (unionBank step f g))] [Fintype (QState (bank step f))]
    [Fintype (QState (bank step g))] :
    Fintype.card (QState (unionBank step f g)) =
      Fintype.card (QState (bank step f)) * Fintype.card (QState (bank step g)) ↔
      ∀ s, compatible step f g s := by
  classical
  rw [← Fintype.card_prod]
  have hi := pairProjection_injective step f g
  constructor
  · intro h s
    have hb := (Fintype.bijective_iff_injective_and_card (pairProjection step f g)).mpr ⟨hi,h⟩
    rcases hb.2 s with ⟨t,rfl⟩
    exact (toCompatible step f g t).property
  · intro h
    have hs : Function.Surjective (pairProjection step f g) := by
      intro s
      rcases h s with ⟨x,hf,hg⟩
      exact ⟨qEncode (unionBank step f g) x, Prod.ext hf hg⟩
    exact ((Fintype.bijective_iff_injective_and_card _).mp ⟨hi,hs⟩).2

#print axioms pairProjection_injective
#print axioms jointEquivCompatible
#print axioms pairProjection_step
#print axioms joint_card_le_product
#print axioms product_saturation_iff

end UCFH.ExactSharedComposition
