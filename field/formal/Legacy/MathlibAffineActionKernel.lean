import Operational
import MathlibTranslationMinimum

namespace UCFH.AffineActionKernel

open UCFH.Operational UCFH.ZModPeriod UCFH.TranslationMinimum

variable {p : Nat} [NeZero p]
variable {V I H : Type*} [AddCommGroup V] [Module (ZMod p) V]

inductive Action (V I : Type*)
  | translate (h : V)
  | affine (i : I)

def linearPart (A : I → V →ₗ[ZMod p] V) : Action V I → (V →ₗ[ZMod p] V)
  | .translate _ => LinearMap.id
  | .affine i => A i

def worldStep (A : I → V →ₗ[ZMod p] V) (b : I → V) : Action V I → V → V
  | .translate h, x => x + h
  | .affine i, x => A i x + b i

def system (A : I → V →ₗ[ZMod p] V) (b : I → V) (f : V → H) :
    Machine V (Action V I) Unit H :=
  ⟨worldStep A b, fun _ => f⟩

def linearRun (A : I → V →ₗ[ZMod p] V) :
    List (Action V I) → (V →ₗ[ZMod p] V)
  | [] => LinearMap.id
  | a :: w => (linearRun A w).comp (linearPart A a)

theorem step_difference (A : I → V →ₗ[ZMod p] V) (b : I → V)
    (a : Action V I) (x y : V) :
    worldStep A b a y - worldStep A b a x = linearPart A a (y-x) := by
  cases a with
  | translate h =>
    change (y+h) - (x+h) = y-x
    abel
  | affine i =>
    change (A i y + b i) - (A i x + b i) = A i (y-x)
    rw [map_sub]
    abel

theorem run_difference (A : I → V →ₗ[ZMod p] V) (b : I → V) (f : V → H)
    (w : List (Action V I)) (x y : V) :
    run (system A b f) w y - run (system A b f) w x = linearRun A w (y-x) := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    change run (system A b f) w (worldStep A b a y) -
      run (system A b f) w (worldStep A b a x) = linearRun A w (linearPart A a (y-x))
    rw [ih, step_difference]

theorem run_append (A : I → V →ₗ[ZMod p] V) (b : I → V) (f : V → H)
    (w z : List (Action V I)) (x : V) :
    run (system A b f) (w ++ z) x =
      run (system A b f) z (run (system A b f) w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    exact ih (worldStep A b a x)

def invariantKernel (A : I → V →ₗ[ZMod p] V) (f : V → H) :
    Submodule (ZMod p) V where
  carrier := {v | ∀ w, linearRun A w v ∈ periodSubmodule (p := p) f}
  zero_mem' := by intro w; rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := by
    intro v u hv hu w
    rw [map_add]
    exact (periodSubmodule (p := p) f).add_mem (hv w) (hu w)
  smul_mem' := by
    intro c v hv w
    rw [map_smul]
    exact (periodSubmodule (p := p) f).smul_mem c (hv w)

theorem kernel_le_period (A : I → V →ₗ[ZMod p] V) (f : V → H) :
    invariantKernel A f ≤ periodSubmodule (p := p) f :=
  fun _ hv => hv []

theorem kernel_invariant (A : I → V →ₗ[ZMod p] V) (f : V → H)
    (i : I) (v : V) (hv : v ∈ invariantKernel A f) :
    A i v ∈ invariantKernel A f :=
  fun w => hv (Action.affine i :: w)

theorem kernel_largest (A : I → V →ₗ[ZMod p] V) (f : V → H)
    (U : Submodule (ZMod p) V) (hP : U ≤ periodSubmodule (p := p) f)
    (hA : ∀ i v, v ∈ U → A i v ∈ U) :
    U ≤ invariantKernel A f := by
  have hrun (w : List (Action V I)) (v : V) (hv : v ∈ U) : linearRun A w v ∈ U := by
    induction w generalizing v with
    | nil => exact hv
    | cons a w ih =>
      cases a with
      | translate h => exact ih v hv
      | affine i => exact ih (A i v) (hA i v hv)
  intro v hv w
  exact hP (hrun w v hv)

theorem behEq_iff_kernel (A : I → V →ₗ[ZMod p] V) (b : I → V) (f : V → H)
    (x y : V) :
    BehEq (system A b f) x y ↔ y-x ∈ invariantKernel A f := by
  constructor
  · intro h w
    let xw := run (system A b f) w x
    let yw := run (system A b f) w y
    have he : same f xw yw := by
      intro t
      have ht := h (w ++ [Action.translate t]) ()
      rw [run_append, run_append] at ht
      exact ht
    have hp := (same_iff_period (p := p) f xw yw).mp he
    change run (system A b f) w y - run (system A b f) w x ∈ _ at hp
    rw [run_difference] at hp
    exact hp
  · intro h w q
    let xw := run (system A b f) w x
    let yw := run (system A b f) w y
    have hp : yw-xw ∈ periodSubmodule (p := p) f := by
      change run (system A b f) w y - run (system A b f) w x ∈ _
      rw [run_difference]
      exact h w
    have he := (same_iff_period (p := p) f xw yw).mpr hp 0
    simpa only [add_zero] using he

#print axioms run_difference
#print axioms run_append
#print axioms kernel_le_period
#print axioms kernel_invariant
#print axioms kernel_largest
#print axioms behEq_iff_kernel

end UCFH.AffineActionKernel
