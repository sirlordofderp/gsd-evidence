import MathlibPartialStableCover
import Mathlib.Data.Fintype.Card

namespace UCFH.ApproximateMigration

open UCFH.PartialStableCover

variable {X Old New P A Q R : Type*}

def CanMigrate (old : Old → Set X) (target : New → Set X) (P : Type*) : Prop :=
  ∃ (patch : (o : Old) → {x : X // x ∈ old o} → P)
    (decode : Old → P → New),
      ∀ o (x : {x : X // x ∈ old o}), x.val ∈ target (decode o (patch o x))

def CanCoverEach (old : Old → Set X) (target : New → Set X) (P : Type*) : Prop :=
  ∀ o, ∃ labels : P → New, ∀ x ∈ old o, ∃ p, x ∈ target (labels p)

theorem migration_iff_cell_cover (old : Old → Set X) (target : New → Set X) :
    CanMigrate old target P ↔ CanCoverEach old target P := by
  constructor
  · rintro ⟨patch,decode,h⟩ o
    exact ⟨decode o, fun x hx => ⟨patch o ⟨x,hx⟩, h o ⟨x,hx⟩⟩⟩
  · intro h
    classical
    let decode : Old → P → New := fun o => Classical.choose (h o)
    have hd (o : Old) (x : {x : X // x ∈ old o}) :
        ∃ p, x.val ∈ target (decode o p) := Classical.choose_spec (h o) x.val x.property
    exact ⟨fun o x => Classical.choose (hd o x), decode,
      fun o x => Classical.choose_spec (hd o x)⟩

theorem migrate_to_stable_cover
    {step : A → X → Option X} {allowed : X → Q → R → Prop}
    (old : Old → Set X) (C : Cover step allowed New) (h : CanCoverEach old C.cell P) :
    ∃ (patch : (o : Old) → {x : X // x ∈ old o} → P) (decode : Old → P → New),
      ∀ o (x : {x : X // x ∈ old o}) (w : List A) (y : X),
        runRaw step w x.val = some y →
        ∀ q, allowed y q (C.reply q (runCode C.update w (decode o (patch o x)))) := by
  rcases (migration_iff_cell_cover old C.cell).mpr h with ⟨patch,decode,he⟩
  refine ⟨patch,decode,?_⟩
  intro o x w y hy q
  exact C.locally_correct _ y
    (cover_run C w x.val y _ (he o x) hy) q

def compatibleTarget (old : Old → Set X) (code : X → New) (o : Old) : Type _ :=
  {s : New // ∃ x ∈ old o, code x = s}

theorem exact_cell_targets_lower (old : Old → Set X) (code : X → New) (o : Old)
    [Fintype (compatibleTarget old code o)] [Fintype P]
    (h : CanMigrate old (fun j => {x | code x = j}) P) :
    Fintype.card (compatibleTarget old code o) ≤ Fintype.card P := by
  classical
  rcases (migration_iff_cell_cover old (fun j => {x | code x = j})).mp h o with ⟨labels,hl⟩
  have hp (s : compatibleTarget old code o) : ∃ p, labels p = s.val := by
    rcases s.property with ⟨x,hx,hc⟩
    rcases hl x hx with ⟨p,he⟩
    change code x = labels p at he
    exact ⟨p, he.symm.trans hc⟩
  apply Fintype.card_le_of_injective (fun s => Classical.choose (hp s))
  intro s t he
  apply Subtype.ext
  exact (Classical.choose_spec (hp s)).symm.trans
    ((congrArg labels he).trans (Classical.choose_spec (hp t)))

theorem exact_cell_targets_attain (old : Old → Set X) (code : X → New) (default : New)
    (embed : ∀ o, compatibleTarget old code o ↪ P) :
    CanMigrate old (fun j => {x | code x = j}) P := by
  classical
  apply (migration_iff_cell_cover old _).mpr
  intro o
  let labels : P → New := fun p =>
    if h : ∃ s : compatibleTarget old code o, embed o s = p then
      (Classical.choose h).val else default
  refine ⟨labels, ?_⟩
  intro x hx
  let s : compatibleTarget old code o := ⟨code x, x,hx,rfl⟩
  have hs : ∃ t : compatibleTarget old code o, embed o t = embed o s := ⟨s,rfl⟩
  refine ⟨embed o s, ?_⟩
  change code x = labels (embed o s)
  dsimp only [labels]
  rw [dif_pos hs]
  have he := (embed o).injective (Classical.choose_spec hs)
  exact (congrArg Subtype.val he).symm

theorem without_world_iff_single_target (old : Old → Set X) (target : New → Set X)
    [Nonempty P] :
    (∃ (patch : Old → P) (decode : Old → P → New),
      ∀ o, old o ⊆ target (decode o (patch o))) ↔
      ∀ o, ∃ j, old o ⊆ target j := by
  constructor
  · rintro ⟨patch, decode, h⟩ o
    exact ⟨decode o (patch o), h o⟩
  · intro h
    classical
    exact ⟨fun _ => Classical.arbitrary P, fun o _ => Classical.choose (h o),
      fun o => Classical.choose_spec (h o)⟩

#print axioms migration_iff_cell_cover
#print axioms without_world_iff_single_target
#print axioms migrate_to_stable_cover
#print axioms exact_cell_targets_lower
#print axioms exact_cell_targets_attain

end UCFH.ApproximateMigration
