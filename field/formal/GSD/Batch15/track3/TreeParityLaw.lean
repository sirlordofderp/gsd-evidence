import Mathlib.Data.Fintype.Card
namespace GSD.B15.TreeParityLaw

inductive Shape where
| leaf
| fork (left right : Shape)

def Leaves : Shape → Type
  | .leaf => Bool
  | .fork l r => Leaves l × Leaves r

def Draws : Shape → Type
  | .leaf => Unit
  | .fork l r => Bool × Draws l × Draws r

def parity : (t : Shape) → Leaves t → Bool
  | .leaf, x => x
  | .fork l r, x => (parity l x.1).xor (parity r x.2)

def emit : (t : Shape) → Bool → Draws t → Leaves t
  | .leaf, p, _ => p
  | .fork l r, p, d => (emit l d.1 d.2.1, emit r (d.1.xor p) d.2.2)

def recover : (t : Shape) → Leaves t → Draws t
  | .leaf, _ => ()
  | .fork l r, x => (parity l x.1, recover l x.1, recover r x.2)

private lemma cancel (a b : Bool) : a.xor (a.xor b) = b := by cases a <;> cases b <;> rfl

theorem parity_emit (t : Shape) (p : Bool) (d : Draws t) :
    parity t (emit t p d) = p := by
  induction t generalizing p with
  | leaf => rfl
  | fork l r hl hr => exact (by simpa only [emit, parity, hl, hr] using cancel d.1 p)

theorem recover_emit (t : Shape) (p : Bool) (d : Draws t) :
    recover t (emit t p d) = d := by
  induction t generalizing p with
  | leaf => cases d; rfl
  | fork l r hl hr => simp only [emit, recover, parity_emit, hl, hr]; rfl

theorem emit_recover (t : Shape) (x : Leaves t) :
    emit t (parity t x) (recover t x) = x := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp only [emit, parity, recover, cancel, hl, hr]; rfl

def parityEquiv (t : Shape) (p : Bool) : Draws t ≃ {x : Leaves t // parity t x = p} where
  toFun d := ⟨emit t p d, parity_emit t p d⟩
  invFun x := recover t x.val
  left_inv := recover_emit t p
  right_inv x := by
    apply Subtype.ext
    change emit t p (recover t x.val) = x.val
    exact (congrArg (fun q => emit t q (recover t x.val)) x.property.symm).trans (emit_recover t x.val)

theorem unique_draws (t : Shape) (p : Bool) (x : Leaves t) (h : parity t x = p) :
    ∃! d, emit t p d = x := by
  refine ⟨recover t x, ?_, ?_⟩
  · rw [← h]; exact emit_recover t x
  · intro d hd
    rw [← hd, recover_emit]

end GSD.B15.TreeParityLaw
