import Lean

namespace Genesis.StagingImages

-- A simultaneous message model on a Cartesian source: the messages can
-- depend on one input apiece, and there is no interaction.
def Simul {X Y R : Type} (task : X → Y → R) (L M : Type) : Prop :=
  ∃ (sendL : X → L) (sendR : Y → M) (read : L → M → R),
    ∀ x y, read (sendL x) (sendR y) = task x y

def Img {X V : Type} (f : X → V) := {z : V // ∃ x, f x = z}
def Fits (U V : Type) := ∃ e : U → V, ∀ a b, e a = e b → a = b

-- If the task separates distinct f- and g-images at fixed references,
-- their images give the individual, simultaneously attainable capacities.
theorem capacity_iff {X Y U V R L M : Type} [Inhabited R]
    (f : X → U) (g : Y → V) (combine : U → V → R) (x0 : X) (y0 : Y)
    (sepL : ∀ a b, combine a (g y0) = combine b (g y0) → a = b)
    (sepR : ∀ a b, combine (f x0) a = combine (f x0) b → a = b) :
    Simul (fun x y => combine (f x) (g y)) L M ↔
      Fits (Img f) L ∧ Fits (Img g) M := by
  let _ := Classical.propDecidable
  constructor
  · rintro ⟨l,r,d,h⟩
    constructor
    · refine ⟨fun a => l (Classical.choose a.property), ?_⟩
      intro a b eqv
      apply Subtype.eq
      have p := congrArg (fun z => d z (r y0)) eqv
      change d (l _) _ = d (l _) _ at p
      simp only [h, Classical.choose_spec a.property,Classical.choose_spec b.property] at p
      exact sepL _ _ p
    · refine ⟨fun a => r (Classical.choose a.property), ?_⟩
      intro a b eqv
      apply Subtype.eq
      have p := congrArg (fun z => d (l x0) z) eqv
      change d _ (r _) = d _ (r _) at p
      simp only [h, Classical.choose_spec a.property,Classical.choose_spec b.property] at p
      exact sepR _ _ p
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    let lf : X → Img f := fun x => ⟨f x, x, rfl⟩
    let rg : Y → Img g := fun y => ⟨g y, y, rfl⟩
    let d (l : L) (m : M) : R :=
      if a : ∃ s, i s = l then
        if b : ∃ t, j t = m then
          combine (Classical.choose a).val (Classical.choose b).val
        else default
      else default
    refine ⟨fun x => i (lf x), fun y => j (rg y), d, ?_⟩
    intro x y
    have a : ∃ s, i s = i (lf x) := ⟨_,rfl⟩
    have b : ∃ t, j t = j (rg y) := ⟨_,rfl⟩
    simp only [d,dif_pos a,dif_pos b]
    rw [hi _ _ (Classical.choose_spec a),hj _ _ (Classical.choose_spec b)]
    
theorem xor_specialization {X Y I L M : Type} (f : X → I → Bool) (g : Y → I → Bool)
    (x0 : X) (y0 : Y) :
    Simul (fun x y k => xor (f x k) (g y k)) L M ↔ Fits (Img f) L ∧ Fits (Img g) M := by
  apply capacity_iff f g (fun u v k => xor (u k) (v k)) x0 y0
  · intro a b h
    funext k
    have e := congrFun h k
    cases ea : a k <;> cases eb : b k <;> cases eg : g y0 k <;> simp_all
  · intro a b h
    funext k
    have e := congrFun h k
    cases ea : a k <;> cases eb : b k <;> cases ef : f x0 k <;> simp_all

end Genesis.StagingImages

#print axioms Genesis.StagingImages.capacity_iff
#print axioms Genesis.StagingImages.xor_specialization
