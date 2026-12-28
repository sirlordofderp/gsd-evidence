import Lean

/- C033. Finite pixel and mask domains are represented extensionally as predicates.
   A mask is covered iff each of its pixels has a contained dictionary piece.
   For finite canvases this is exactly generation by the union of a subcollection.
   This module proves that equivalence as a set-indexed cover, then derives the
   negative-interval and exact existential-positive criterion. -/
namespace CSC04.MaskEvidence
variable {U : Type}
abbrev Mask (U : Type) := U → Prop
abbrev Dict (U : Type) := Mask U → Prop
def Sub (A B : Mask U) := ∀ x, A x → B x
def Cov (D : Dict U) (Y : Mask U) (u : U) :=
  ∃ A, D A ∧ Sub A Y ∧ A u
def Accept (D : Dict U) (Y : Mask U) := ∀ u, Y u → Cov D Y u
def Generates (D : Dict U) (Y : Mask U) :=
  ∃ pieces : Dict U, (∀ A, pieces A → D A) ∧ ∀ u, Y u ↔ ∃ A, pieces A ∧ A u
theorem accept_iff_generates (D : Dict U) (Y : Mask U) : Accept D Y ↔ Generates D Y := by
  constructor
  · intro h
    refine ⟨fun A => D A ∧ Sub A Y, fun _ ha => ha.1, ?_⟩
    intro u; constructor
    · intro hu; obtain ⟨A, hd, hs, ha⟩ := h u hu; exact ⟨A, ⟨hd,hs⟩, ha⟩
    · intro he; obtain ⟨A, hA, hu⟩ := he; exact hA.2 _ hu
  · intro hg; obtain ⟨ps,hp,h⟩ := hg; intro u hu
    obtain ⟨A,hA,ha⟩ := (h u).mp hu
    exact ⟨A,hp A hA,fun v hv => (h v).mpr ⟨A,hA,hv⟩,ha⟩
def Add (D : Dict U) (X : Mask U) : Dict U := fun A => D A ∨ A = X
def Gap (D : Dict U) (Y : Mask U) : Mask U := fun u => Y u ∧ ¬ Cov D Y u
theorem negative_interval (D : Dict U) (X Y : Mask U) (hneg : ¬ Accept D Y) :
    Accept (Add D X) Y ↔ Sub X Y ∧ Sub (Gap D Y) X := by
  constructor
  · intro h
    have uncovered : ∃ u, Y u ∧ ¬ Cov D Y u := by
      apply Classical.byContradiction; intro no
      exact hneg (fun v hv => Classical.byContradiction (fun bad => no ⟨v,hv,bad⟩))
    obtain ⟨v,hv,hn⟩ := uncovered
    obtain ⟨A,hA,hs,ha⟩ := h v hv
    have eqX : A = X := (Or.resolve_left hA) (fun hd => hn ⟨A,hd,hs,ha⟩)
    refine ⟨eqX ▸ hs, ?_⟩
    intro w hw; obtain ⟨B,hB,hb,hw'⟩ := h w hw.1
    have eqB : B = X := (Or.resolve_left hB) (fun hd => hw.2 ⟨B,hd,hb,hw'⟩)
    exact eqB ▸ hw'
  · intro hh u hy
    by_cases hc : Cov D Y u
    · obtain ⟨A,ha,hs,hu⟩ := hc; exact ⟨A, Or.inl ha, hs, hu⟩
    · exact ⟨X,Or.inr rfl,hh.1,hh.2 u ⟨hy,hc⟩⟩
def Compatible (P N D : Dict U) :=
  (∀ Y, P Y → Accept D Y) ∧ (∀ Y, N Y → ¬ Accept D Y)
theorem generates_self {D : Dict U} {Y : Mask U} (h : D Y) : Accept D Y :=
  fun _ hu => ⟨Y,h,fun _ v => v,hu⟩
theorem cover_trans {P D : Dict U} (hp : ∀ A, P A → Accept D A)
    {Y : Mask U} (hy : Accept P Y) : Accept D Y := by
  intro u hu; obtain ⟨A,ha,hs,hu'⟩ := hy u hu
  obtain ⟨B,hb,hba,hbu⟩ := hp A ha u hu'
  exact ⟨B,hb,fun x hx => hs x (hba x hx),hbu⟩
theorem candidate_possible (P N : Dict U) (X : Mask U)
    (coherent : ∀ Y, N Y → ¬ Accept P Y) :
    (∃ D, Compatible P N D ∧ Accept D X) ↔
      ¬ ∃ Y, N Y ∧ Sub X Y ∧ Sub (Gap P Y) X := by
  constructor
  · rintro ⟨D,h,hX⟩ ⟨Y,hn,hi⟩
    apply h.2 Y hn
    apply cover_trans (P := Add P X)
    · intro A ha
      rcases ha with ha | rfl
      · exact h.1 A ha
      · exact hX
    · exact (negative_interval P X Y (coherent Y hn)).mpr hi
  · intro clear
    refine ⟨Add P X, ⟨fun A ha => generates_self (Or.inl ha : Add P X A), ?_⟩,
      generates_self (Or.inr rfl : Add P X X)⟩
    intro Y hn hy
    exact clear ⟨Y,hn,(negative_interval P X Y (coherent Y hn)).mp hy⟩
end CSC04.MaskEvidence
