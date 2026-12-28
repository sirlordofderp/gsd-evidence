import Lean

namespace UCFH.Information

universe u v w z

def Factors {X : Type u} {S : Type v} {Y : Type w}
    (keep : X → S) (need : X → Y) : Prop :=
  ∃ decode : S → Y, ∀ x, decode (keep x) = need x

def FiberConstant {X : Type u} {S : Type v} {Y : Type w}
    (keep : X → S) (need : X → Y) : Prop :=
  ∀ ⦃x x' : X⦄, keep x = keep x' → need x = need x'

theorem fiber_of_factor {X : Type u} {S : Type v} {Y : Type w}
    {keep : X → S} {need : X → Y} (h : Factors keep need) :
    FiberConstant keep need := by
  intro x x' hx
  obtain ⟨d, hd⟩ := h
  calc
    need x = d (keep x) := (hd x).symm
    _ = d (keep x') := congrArg d hx
    _ = need x' := hd x'

-- The fallback is used only at unreachable summaries.
theorem factor_of_fiber {X : Type u} {S : Type v} {Y : Type w}
    (keep : X → S) (need : X → Y) (fallback : Y)
    (hf : FiberConstant keep need) : Factors keep need := by
  letI := Classical.propDecidable
  let d : S → Y := fun s =>
    if h : ∃ x, keep x = s then need (Classical.choose h) else fallback
  refine ⟨d, ?_⟩
  intro x
  have h : ∃ x', keep x' = keep x := ⟨x, rfl⟩
  have he : keep (Classical.choose h) = keep x := Classical.choose_spec h
  simpa only [d, dif_pos h] using
    (hf (x := Classical.choose h) (x' := x) he)

theorem factors_iff_fiber {X : Type u} {S : Type v} {Y : Type w}
    (keep : X → S) (need : X → Y) (fallback : Y) :
    Factors keep need ↔ FiberConstant keep need :=
  ⟨fiber_of_factor, factor_of_fiber keep need fallback⟩

theorem collision_forbids {X : Type u} {S : Type v} {Y : Type w}
    {keep : X → S} {need : X → Y} {x x' : X}
    (same : keep x = keep x') (different : need x ≠ need x') :
    ¬ Factors keep need := by
  intro h
  exact different (fiber_of_factor h same)

theorem patch_must_separate {X : Type u} {S : Type v} {P : Type z} {Y : Type w}
    {keep : X → S} {patch : X → P} {need : X → Y} {x x' : X}
    (sameOld : keep x = keep x') (different : need x ≠ need x')
    (h : Factors (fun a => (keep a, patch a)) need) :
    patch x ≠ patch x' := by
  intro samePatch
  have hp : (keep x, patch x) = (keep x', patch x') := by
    rw [sameOld, samePatch]
  obtain ⟨d, hd⟩ := h
  exact different ((hd x).symm.trans ((congrArg d hp).trans (hd x')))

theorem factors_compose {X : Type u} {S : Type v} {T : Type z} {Y : Type w}
    {keep : X → S} {middle : X → T} {need : X → Y}
    (h₁ : Factors keep middle) (h₂ : Factors middle need) :
    Factors keep need := by
  obtain ⟨d₁, e₁⟩ := h₁
  obtain ⟨d₂, e₂⟩ := h₂
  refine ⟨fun s => d₂ (d₁ s), ?_⟩
  intro x
  show d₂ (d₁ (keep x)) = need x
  rw [e₁ x, e₂ x]

def trace {S : Type u} {A : Type v} {Y : Type w}
    (step : S → A → S) (answer : S → Y) (s : S) : List A → List Y
  | [] => [answer s]
  | a :: as => answer s :: trace step answer (step s a) as

-- Verify commutation and answer preservation locally, then substitute for all words.
theorem certified_replacement {S : Type u} {T : Type v} {A : Type w} {Y : Type z}
    (sourceStep : S → A → S) (targetStep : T → A → T)
    (sourceAnswer : S → Y) (targetAnswer : T → Y)
    (mapState : S → T)
    (sim : ∀ s a, mapState (sourceStep s a) = targetStep (mapState s) a)
    (read : ∀ s, targetAnswer (mapState s) = sourceAnswer s)
    (s : S) (word : List A) :
    trace targetStep targetAnswer (mapState s) word =
      trace sourceStep sourceAnswer s word := by
  induction word generalizing s with
  | nil => simp only [trace, read]
  | cons a as ih =>
    simp only [trace, read]
    rw [← sim s a, ih (sourceStep s a)]

def oldBit : Bool × Bool → Bool := Prod.fst
def requiredBit : Bool × Bool → Bool := Prod.snd

theorem bool_old_is_insufficient : ¬ Factors oldBit requiredBit :=
  collision_forbids
    (x := (false, false)) (x' := (false, true)) rfl
    (by intro h; cases h)

theorem bool_patch_is_sufficient :
    Factors (fun x => (oldBit x, requiredBit x)) requiredBit :=
  ⟨Prod.snd, fun _ => rfl⟩

#print axioms fiber_of_factor
#print axioms factor_of_fiber
#print axioms factors_iff_fiber
#print axioms collision_forbids
#print axioms patch_must_separate
#print axioms factors_compose
#print axioms certified_replacement
#print axioms bool_old_is_insufficient
#print axioms bool_patch_is_sufficient

end UCFH.Information
