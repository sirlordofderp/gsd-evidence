import Lean

namespace UCFH.Wave23

universe u

abbrev Pred (α : Type u) := α → Prop

def Included {α : Type u} (S T : Pred α) : Prop :=
  ∀ x, S x → T x

def union {α : Type u} (S T : Pred α) : Pred α :=
  fun x => S x ∨ T x

structure Closure (α : Type u) where
  close : Pred α → Pred α
  monotone : ∀ S T, Included S T → Included (close S) (close T)
  extensive : ∀ S, Included S (close S)
  idempotent : ∀ S, Included (close (close S)) (close S)

-- A stronger transfer rule: the old engine need not itself be used
-- after deployment. Only its extensivity and pointwise soundness for
-- the new engine are used here.
theorem extension_reuse_pointwise {α : Type u}
    (old new : Closure α)
    (sound : ∀ S, Included (old.close S) (new.close S))
    (S T : Pred α) (x : α) :
    new.close (union (old.close S) T) x ↔ new.close (union S T) x := by
  constructor
  · intro hx
    have h : Included (union (old.close S) T) (new.close (union S T)) := by
      intro y hy
      cases hy with
      | inl hs =>
        exact new.monotone S (union S T)
          (fun z hz => Or.inl hz) y (sound S y hs)
      | inr ht =>
        exact new.extensive (union S T) y (Or.inr ht)
    exact new.idempotent (union S T) x
      (new.monotone (union (old.close S) T) (new.close (union S T)) h x hx)
  · intro hx
    have h : Included (union S T) (union (old.close S) T) := by
      intro y hy
      cases hy with
      | inl hs => exact Or.inl (old.extensive S y hs)
      | inr ht => exact Or.inr ht
    exact new.monotone (union S T) (union (old.close S) T) h x hx

theorem extension_reuse {α : Type u}
    (old new : Closure α)
    (sound : ∀ S, Included (old.close S) (new.close S))
    (S T : Pred α) :
    new.close (union (old.close S) T) = new.close (union S T) := by
  funext x
  exact propext (extension_reuse_pointwise old new sound S T x)

theorem closure_after_adding_evidence {α : Type u}
    (cl : Closure α) (S T : Pred α) :
    cl.close (union (cl.close S) T) = cl.close (union S T) := by
  exact extension_reuse cl cl (fun _ _ h => h) S T

theorem extension_reuses_closed_seed {α : Type u}
    (old new : Closure α)
    (sound : ∀ S, Included (old.close S) (new.close S))
    (S : Pred α) :
    new.close (old.close S) = new.close S := by
  funext x
  apply propext
  constructor
  · intro hx
    exact new.idempotent S x (new.monotone (old.close S) (new.close S) (sound S) x hx)
  · intro hx
    exact new.monotone S (old.close S) (old.extensive S) x hx

-- Finite mixed-operation witness, without dimension or complexity claims.
abbrev World := Bool × Bool × Bool

def observe (x : World) : Bool :=
  Bool.xor x.1 (Bool.xor x.2.1 x.2.2)

def force (x : World) : World := (true, x.2.1, x.2.2)
def rotate (x : World) : World := (x.2.1, x.2.2, x.1)

def run (op : World → World) : Nat → World → World
  | 0, x => x
  | Nat.succ n, x => run op n (op x)

def leftWorld : World := (false, false, false)
def rightWorld : World := (false, true, true)

theorem force_agrees (n : Nat) :
    observe (run force n leftWorld) = observe (run force n rightWorld) := by
  have fixed (k : Nat) (x : World) :
      run force k (force x) = force x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change run force k (force (force x)) = force x
      have hh : force (force x) = force x := rfl
      rw [hh, ih]
  cases n with
  | zero => rfl
  | succ k =>
    change observe (run force k (force leftWorld)) =
      observe (run force k (force rightWorld))
    rw [fixed, fixed] <;> rfl

theorem rotate_preserves (x : World) :
    observe (rotate x) = observe x := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem rotate_agrees (n : Nat) :
    observe (run rotate n leftWorld) = observe (run rotate n rightWorld) := by
  have h (k : Nat) (x : World) : observe (run rotate k x) = observe x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      change observe (run rotate k (rotate x)) = observe x
      exact (ih (rotate x)).trans (rotate_preserves x)
  rw [h, h] <;> rfl

theorem mixed_separates :
    observe (force (rotate leftWorld)) ≠ observe (force (rotate rightWorld)) := by
  decide

#print axioms extension_reuse_pointwise
#print axioms extension_reuse
#print axioms closure_after_adding_evidence
#print axioms extension_reuses_closed_seed
#print axioms force_agrees
#print axioms rotate_agrees
#print axioms mixed_separates

end UCFH.Wave23
