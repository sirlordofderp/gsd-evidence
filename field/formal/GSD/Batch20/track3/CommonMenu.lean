import Lean

namespace GSD.B20.CommonMenu

/-- The dimension is k+4: e₀,e₁,e₂ and k+1 tail coordinates starting at e₃. -/
structure Cube (k : Nat) where
  c0 : Bool
  c1 : Bool
  c2 : Bool
  tail : Fin (k+1) → Bool

structure NoiseB (k : Nat) where
  c1 : Bool
  c2 : Bool
  tail : Fin (k+1) → Bool

def zeroB (k : Nat) : NoiseB k := ⟨false, false, fun _ => false⟩

def up {k : Nat} (x : Cube k) (i : Fin (k+1)) : Bool :=
  if h : i.val + 1 < k+1 then x.tail ⟨i.val+1,h⟩ else false

/-- A's single uniform noise bit flips both c1 and c2; their XOR survives. -/
def actA {k : Nat} (x : Cube k) (u : Bool) : Cube k :=
  ⟨x.c1, Bool.xor (x.tail 0) u, u, up x⟩

/-- B copies c2 to c0 and replaces all other coordinates by uniform bits. -/
def actB {k : Nat} (x : Cube k) (u : NoiseB k) : Cube k :=
  ⟨x.c2, u.c1, u.c2, u.tail⟩

def Retains {X R T : Type} (p : X → R) (f : X → T) : Prop :=
  ∀ x y, p x = p y → f x = f y

/-- Equality of finite uniform output multisets expressed by a bijective pairing
of noise labels with matching recorded outputs, not matching the labels themselves. -/
def Exact {X R E : Type} (p : X → R) (step : X → E → X) : Prop :=
  ∀ x y, p x = p y → ∃ (f g : E → E),
    (∀ u, g (f u) = u) ∧ (∀ u, f (g u) = u) ∧
    ∀ u, p (step x u) = p (step y (f u))

/-- Relational equality of the sets of reachable labels. Its one-sided
form suffices because the starting-state equality is symmetric. -/
def SameSupport {X R E : Type} (p : X → R) (step : X → E → X) : Prop :=
  ∀ x y, p x = p y → ∀ u, ∃ v, p (step x u) = p (step y v)

theorem exact_sameSupport {X R E : Type} {p : X → R} {step : X → E → X}
    (h : Exact p step) : SameSupport p step := by
  intro x y hp u
  obtain ⟨f,_,_,_,hf⟩ := h x y hp
  exact ⟨f u,hf u⟩

def recordA {k : Nat} (x : Cube k) : Bool × Bool := (x.c0, x.c1)
def recordB {k : Nat} (x : Cube k) : Bool × Bool := (x.c0, x.c2)
def summed {k : Nat} (x : Cube k) : Bool × Bool × Bool := (x.c0,x.c1,x.c2)

theorem individual_records_retain (k : Nat) :
    Retains (@recordA k) Cube.c0 ∧ Retains (@recordB k) Cube.c0 :=
  ⟨fun _ _ h => congrArg Prod.fst h, fun _ _ h => congrArg Prod.fst h⟩

theorem recordA_exact (k : Nat) : Exact (@recordA k) actA := by
  intro x y h
  have h1 : x.c1 = y.c1 := congrArg Prod.snd h
  let flip : Bool → Bool := fun u => Bool.xor (Bool.xor (x.tail 0) (y.tail 0)) u
  have invol : ∀ u, flip (flip u) = u := by
    intro u
    dsimp [flip]
    cases x.tail 0 <;> cases y.tail 0 <;> cases u <;> rfl
  refine ⟨flip,flip,invol,invol,?_⟩
  intro u
  unfold recordA actA
  dsimp [flip]
  rw [h1]
  cases x.tail 0 <;> cases y.tail 0 <;> cases u <;> rfl

theorem recordB_exact (k : Nat) : Exact (@recordB k) actB := by
  intro x y h
  have h2 : x.c2 = y.c2 := congrArg Prod.snd h
  exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => by simp [recordB,actB,h2]⟩

theorem needs_c1 {k : Nat} {R : Type} {p : Cube k → R}
    (h0 : Retains p Cube.c0) (hA : SameSupport p actA) : Retains p Cube.c1 := by
  intro x y h
  obtain ⟨_,hf⟩ := hA x y h false
  exact h0 _ _ hf

theorem needs_c2 {k : Nat} {R : Type} {p : Cube k → R}
    (h0 : Retains p Cube.c0) (hB : SameSupport p actB) : Retains p Cube.c2 := by
  intro x y h
  obtain ⟨_,hf⟩ := hB x y h (zeroB k)
  exact h0 _ _ hf

theorem recordA_coarsest {k : Nat} {R : Type} {p : Cube k → R}
    (h0 : Retains p Cube.c0) (hA : SameSupport p actA) : Retains p recordA := by
  intro x y h
  exact Prod.ext (h0 _ _ h) (needs_c1 h0 hA _ _ h)

theorem recordB_coarsest {k : Nat} {R : Type} {p : Cube k → R}
    (h0 : Retains p Cube.c0) (hB : SameSupport p actB) : Retains p recordB := by
  intro x y h
  exact Prod.ext (h0 _ _ h) (needs_c2 h0 hB _ _ h)

theorem recordA_four {k : Nat} (b : Bool × Bool) :
    ∃ x : Cube k, recordA x = b :=
  ⟨⟨b.1,b.2,false,fun _ => false⟩,rfl⟩

theorem recordB_four {k : Nat} (b : Bool × Bool) :
    ∃ x : Cube k, recordB x = b :=
  ⟨⟨b.1,false,b.2,fun _ => false⟩,rfl⟩

theorem needs_first_tail {k : Nat} {R : Type} {p : Cube k → R}
    (h1 : Retains p Cube.c1) (h2 : Retains p Cube.c2) (hA : SameSupport p actA) :
    Retains p (fun x => x.tail 0) := by
  intro x y h
  obtain ⟨v,hf⟩ := hA x y h false
  have hb : false = v := h2 _ _ hf
  have ht : Bool.xor (x.tail 0) false = Bool.xor (y.tail 0) v :=
    h1 _ _ hf
  simpa [← hb] using ht

theorem needs_all_tail {k : Nat} {R : Type} {p : Cube k → R}
    (h0 : Retains p (fun x => x.tail 0)) (hA : SameSupport p actA) :
    ∀ i : Fin (k+1), Retains p (fun x => x.tail i) := by
  have each : ∀ (j : Nat) (hj : j < k+1), Retains p (fun x => x.tail ⟨j,hj⟩) := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih =>
      intro hj x y hp
      have hj' : j < k+1 := by omega
      obtain ⟨_,hf⟩ := hA x y hp false
      have e := ih hj' _ _ hf
      simpa [actA,up,hj] using e
  intro i
  exact each i.val i.isLt

theorem joint_record_injective {k : Nat} {R : Type} {p : Cube k → R}
    (h0 : Retains p Cube.c0) (hA : SameSupport p actA) (hB : SameSupport p actB)
    (x y : Cube k) (h : p x = p y) : x = y := by
  have h1 := needs_c1 h0 hA
  have h2 := needs_c2 h0 hB
  have ht := needs_all_tail (needs_first_tail h1 h2 hA) hA
  have eq0 := h0 _ _ h
  have eq1 := h1 _ _ h
  have eq2 := h2 _ _ h
  have eqt : x.tail = y.tail := funext (fun i => ht i _ _ h)
  cases x; cases y
  simp_all

theorem joint_exact_injective {k : Nat} {R : Type} {p : Cube k → R}
    (h0 : Retains p Cube.c0) (hA : Exact p actA) (hB : Exact p actB)
    (x y : Cube k) (h : p x = p y) : x = y :=
  joint_record_injective h0 (exact_sameSupport hA) (exact_sameSupport hB) x y h

theorem identity_exact {X E : Type} (step : X → E → X) : Exact id step := by
  intro x y h
  change x = y at h
  subst y
  exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem summed_not_exact_A (k : Nat) : ¬ Exact (@summed k) actA := by
  intro hA
  let x : Cube k := ⟨false,false,false,fun _ => false⟩
  let y : Cube k := ⟨false,false,false,fun _ => true⟩
  have h1 : Retains (@summed k) Cube.c1 := fun _ _ h => congrArg (fun b => b.2.1) h
  have h2 : Retains (@summed k) Cube.c2 := fun _ _ h => congrArg (fun b => b.2.2) h
  have absurd : false = true := needs_first_tail h1 h2 (exact_sameSupport hA) x y rfl
  contradiction

end GSD.B20.CommonMenu
