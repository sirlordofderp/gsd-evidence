import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Finite traces and their outputs, realization of named effect pullbacks, and
duality of section invariance: three separate conditionals. No implication of
physical reversal, global optimality, or unique syntactic effect names.
-/
namespace GSD.B28.MarkedIntertwining

def runWord {A S : Type*} (step : A → S → S) : List A → S → S
  | [], s => s
  | a :: w, s => runWord step w (step a s)

theorem trace_map {A S T : Type*} (u : A → S → S) (v : A → T → T)
    (f : S → T) (h : ∀ a s, f (u a s) = v a (f s)) (w : List A) (s : S) :
    f (runWord u w s) = runWord v w (f s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact (ih (u a s)).trans (congrArg (runWord v w) (h a s))

theorem certified_readout {A S T I Q V : Type*} (u : A → S → S) (v : A → T → T)
    (f : S → T) (s₀ : I → S) (t₀ : I → T) (p : S → Q → V) (q : T → Q → V)
    (h₀ : ∀ i, f (s₀ i) = t₀ i) (hs : ∀ a s, f (u a s) = v a (f s))
    (hr : ∀ s j, p s j = q (f s) j) (i : I) (w : List A) (j : Q) :
    p (runWord u w (s₀ i)) j = q (runWord v w (t₀ i)) j := by
  rw [hr, trace_map u v f hs, h₀]

theorem no_infinite_replacements {S : Type*} (r : S → S → Prop)
    (budget : S → Nat) (dec : ∀ x y, r x y → budget y < budget x) :
    ¬ ∃ s : Nat → S, ∀ n, r (s n) (s (n+1)) := by
  intro ⟨s,h⟩
  have bound : ∀ n, budget (s n) + n ≤ budget (s 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have lt := dec _ _ (h n)
      omega
  have := bound (budget (s 0) + 1)
  omega

/-- With only one allowed move (2→1), descent can stop above a cheaper state. -/
theorem suboptimal_stop :
    ∃ (r : Nat → Nat → Prop) (x y : Nat),
      (∀ a b, r a b → b < a) ∧ r x y ∧ (∀ z, ¬ r y z) ∧ (∃ z, z < y) := by
  refine ⟨fun a b => a = 2 ∧ b = 1,2,1,?_,⟨rfl,rfl⟩,?_,⟨0,by decide⟩⟩
  · rintro a b ⟨rfl,rfl⟩; decide
  · intro z hz; exact (by decide : (1:Nat) ≠ 2) hz.1

/-- Constant observations forget whether the hidden command toggles. -/
theorem no_simulation_back :
    (∀ w : List Unit,
      (fun _ : Unit => false) (runWord (fun _ : Unit => id) w ()) =
      (fun _ : Bool => false) (runWord (fun _ : Unit => Bool.not) w false)) ∧
    (∃ g : Bool → Unit, ∀ b, g (!b) = id (g b)) ∧
    ¬ ∃ f : Unit → Bool, ∀ s, f (id s) = !(f s) := by
  refine ⟨fun _ => rfl,⟨fun _ => (),fun _ => rfl⟩,?_⟩
  rintro ⟨f,h⟩
  have bad : f () = !(f ()) := h ()
  cases hh : f () <;> simp [hh] at bad

/-- State separation suffices; no assumption separates two effect names. -/
theorem marked_reconstruction {S A E V : Type*} (val : S → E → V)
    (sep : ∀ x y, (∀ e, val x e = val y e) → x = y) (pb : A → E → E) :
    (∀ a x, ∃ y, ∀ e, val y e = val x (pb a e)) ↔
    ∃! t : A → S → S, ∀ a x e, val (t a x) e = val x (pb a e) := by
  constructor
  · intro h
    let t := fun a x => Classical.choose (h a x)
    have ht : ∀ a x e, val (t a x) e = val x (pb a e) :=
      fun a x => Classical.choose_spec (h a x)
    refine ⟨t,ht,?_⟩
    intro g hg
    funext a x
    exact sep _ _ (fun e => (hg a x e).trans (ht a x e).symm)
  · rintro ⟨t,ht,_⟩ a x
    exact ⟨t a x, ht a x⟩

theorem full_function_pullback {S A V : Type*} (t : A → S → S) :
    ∃! pb : A → (S → V) → (S → V), ∀ a x e, pb a e x = e (t a x) := by
  refine ⟨fun a e x => e (t a x),fun _ _ _ => rfl,?_⟩
  intro g h
  funext a e x
  exact h a x e

/-- With named restricted tests, pullback existence means every composite
has an extant name; no *unique* name is postulated. -/
theorem restricted_effect_stability {S A E V : Type*} (val : S → E → V) (t : A → S → S) :
    (∃ pb : A → E → E, ∀ a e x, val x (pb a e) = val (t a x) e) ↔
    ∀ a e, ∃ j, ∀ x, val x j = val (t a x) e := by
  constructor
  · rintro ⟨pb,h⟩ a e; exact ⟨pb a e,h a e⟩
  · intro h; exact ⟨fun a e => Classical.choose (h a e), fun a e => Classical.choose_spec (h a e)⟩

theorem pullbacks_extensional {S A E V : Type*} (val : S → E → V) (t : A → S → S)
    (p q : A → E → E) (hp : ∀ a e x, val x (p a e) = val (t a x) e)
    (hq : ∀ a e x, val x (q a e) = val (t a x) e) (a : A) (e : E) :
    (fun x => val x (p a e)) = (fun x => val x (q a e)) := by
  funext x; exact (hp a e x).trans (hq a e x).symm

/-- Duplicate effect labels can agree at all states in a state-separating pairing. -/
theorem duplicate_effect_names :
    ∃ (val : Bool → Bool → Bool) (p q : Bool → Bool),
      (∀ x y, (∀ e, val x e = val y e) → x = y) ∧
      p ≠ q ∧ (∀ x e, val x (p e) = val x e) ∧ (∀ x e, val x (q e) = val x e) := by
  exact ⟨fun x _ => x, id, Bool.not, fun _ _ h => h false,
    fun h => Bool.noConfusion (congrFun h false), fun _ _ => rfl, fun _ _ => rfl⟩

/-- Same fixed separating pairing; two different marked pulls implement two
different actions. Omitting the marks cannot select one action. -/
theorem unmarked_two_point :
    ∃ val : Bool → Bool → Bool,
      (∀ x y, (∀ e, val x e = val y e) → x = y) ∧
      (∀ x e, val (id x) e = val x (id e)) ∧
      (∀ x e, val (!x) e = val x (!e)) ∧
      (id : Bool → Bool) ≠ Bool.not := by
  refine ⟨fun x e => x == e, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro x y h; have he := h true; cases x <;> cases y <;> simp_all
  · intro x e; cases x <;> cases e <;> rfl
  · intro h; exact Bool.noConfusion (congrFun h false)

section Hilbert
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

theorem section_iff_reverse_closure (C : E →ₗ[𝕜] F) (L : F →ₗ[𝕜] E)
    (T : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] F) (hl : L = LinearMap.adjoint C) :
    T.comp L = L.comp B ↔ C.comp (LinearMap.adjoint T) = (LinearMap.adjoint B).comp C := by
  subst L
  constructor
  · intro h
    simpa only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint] using
      congrArg (fun f : F →ₗ[𝕜] E => LinearMap.adjoint f) h
  · intro h
    simpa only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint] using
      congrArg (fun f : E →ₗ[𝕜] F => LinearMap.adjoint f) h

theorem selfadjoint_section (C : E →ₗ[𝕜] F) (L : F →ₗ[𝕜] E)
    (T : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] F) (hl : L = LinearMap.adjoint C)
    (hs : C.comp L = LinearMap.id) (ht : LinearMap.adjoint T = T)
    (hc : C.comp T = B.comp C) :
    LinearMap.adjoint B = B ∧ T.comp L = L.comp B := by
  have hB : (C.comp T).comp L = B := by
    rw [hc, LinearMap.comp_assoc,hs,LinearMap.comp_id]
  have hself : LinearMap.adjoint B = B := by
    calc LinearMap.adjoint B = LinearMap.adjoint ((C.comp T).comp L) := congrArg _ hB.symm
         _ = (C.comp T).comp L := by
           subst L
           simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, ht, LinearMap.comp_assoc]
         _ = B := hB
  exact ⟨hself,(section_iff_reverse_closure C L T B hl).mpr (by simpa only [ht,hself] using hc)⟩

end Hilbert
end GSD.B28.MarkedIntertwining
