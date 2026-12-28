import Mathlib.Data.Fintype.BigOperators

namespace UCFH.FloorFiberLaw
universe u v w x y
variable {Fine : Type u} {Coarse : Type v} {Patch : Type w}

abbrev Fiber (p : Fine → Coarse) (c : Coarse) := {f : Fine // p f = c}

theorem patch_fiber_necessity [Fintype Fine] [Fintype Patch] [DecidableEq Coarse]
    (p : Fine → Coarse) (patch : Fine → Patch)
    (h : Function.Injective (fun f => (p f,patch f))) (c : Coarse) :
    Fintype.card (Fiber p c) ≤ Fintype.card Patch := by
  apply Fintype.card_le_of_injective (fun f : Fiber p c => patch f.val)
  intro f g he
  apply Subtype.ext
  apply h
  exact Prod.ext (f.property.trans g.property.symm) he

theorem patch_fiber_sufficiency [Fintype Fine] [Fintype Patch] [DecidableEq Coarse]
    (p : Fine → Coarse)
    (h : ∀ c, Fintype.card (Fiber p c) ≤ Fintype.card Patch) :
    ∃ patch : Fine → Patch, Function.Injective (fun f => (p f,patch f)) := by
  classical
  let e : ∀ c : Coarse, Fiber p c ↪ Patch :=
    fun c => Classical.choice (Function.Embedding.nonempty_of_card_le (h c))
  let patch : Fine → Patch := fun f => e (p f) ⟨f,rfl⟩
  have patch_at (f : Fine) (c : Coarse) (hfc : p f = c) :
      patch f = e c ⟨f,hfc⟩ := by
    subst c
    rfl
  refine ⟨patch,?_⟩
  intro f g hfg
  have hc : p f = p g := congrArg Prod.fst hfg
  have hz : patch f = patch g := congrArg Prod.snd hfg
  have hh : e (p g) ⟨f,hc⟩ = e (p g) ⟨g,rfl⟩ :=
    (patch_at f (p g) hc).symm.trans hz
  exact congrArg Subtype.val ((e (p g)).injective hh)

theorem exact_patch_iff_max_fiber [Fintype Fine] [Fintype Patch] [DecidableEq Coarse]
    (p : Fine → Coarse) :
    (∃ patch : Fine → Patch, Function.Injective (fun f => (p f,patch f))) ↔
      ∀ c, Fintype.card (Fiber p c) ≤ Fintype.card Patch := by
  constructor
  · rintro ⟨patch,h⟩ c
    exact patch_fiber_necessity p patch h c
  · exact patch_fiber_sufficiency p

theorem coherent_patch_chain {Middle : Type x} {P1 : Type y} {P2 : Type w}
    (p : Middle → Coarse) (q : Fine → Middle)
    (a : Middle → P1) (b : Fine → P2)
    (ha : Function.Injective (fun m => (p m,a m)))
    (hb : Function.Injective (fun f => (q f,b f))) :
    Function.Injective (fun f => (p (q f),(a (q f),b f))) := by
  intro f g h
  have hmid : (p (q f),a (q f)) = (p (q g),a (q g)) :=
    Prod.ext (congrArg (fun z : Coarse × (P1 × P2) => z.1) h) (congrArg (fun z : Coarse × (P1 × P2) => z.2.1) h)
  apply hb
  exact Prod.ext (ha hmid) (congrArg (fun z : Coarse × (P1 × P2) => z.2.2) h)

theorem refinement_card_monotone [Fintype Fine] [Fintype Coarse]
    (p : Fine → Coarse) (onto : Function.Surjective p) :
    Fintype.card Coarse ≤ Fintype.card Fine :=
  Fintype.card_le_of_surjective p onto

#print axioms patch_fiber_necessity
#print axioms patch_fiber_sufficiency
#print axioms exact_patch_iff_max_fiber
#print axioms coherent_patch_chain
#print axioms refinement_card_monotone
end UCFH.FloorFiberLaw
