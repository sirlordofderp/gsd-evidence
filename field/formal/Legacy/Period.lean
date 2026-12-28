namespace UCFH.Translation

universe u

structure AdditiveLaws (S : Type u) where
  zero : S
  add : S → S → S
  neg : S → S
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  neg_add : ∀ x, add (neg x) x = zero
  add_neg : ∀ x, add x (neg x) = zero

structure InvariantEquiv {S : Type u} (G : AdditiveLaws S) where
  rel : S → S → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  shift : ∀ a {x y}, rel x y → rel (G.add a x) (G.add a y)

variable {S : Type u}

-- Difference of destination y relative to starting point x.
def difference (G : AdditiveLaws S) (x y : S) : S :=
  G.add (G.neg x) y

def Period {G : AdditiveLaws S} (E : InvariantEquiv G) (v : S) : Prop :=
  E.rel G.zero v

theorem add_difference_cancel (G : AdditiveLaws S) (x y : S) :
    G.add x (difference G x y) = y := by
  change G.add x (G.add (G.neg x) y) = y
  rw [← G.add_assoc x (G.neg x) y, G.add_neg x, G.zero_add y]

theorem equiv_iff_period {G : AdditiveLaws S} (E : InvariantEquiv G)
    (x y : S) : E.rel x y ↔ Period E (difference G x y) := by
  constructor
  · intro h
    have k := E.shift (G.neg x) h
    rw [G.neg_add x] at k
    exact k
  · intro h
    change E.rel G.zero (difference G x y) at h
    have k := E.shift x h
    rw [G.add_zero x, add_difference_cancel G x y] at k
    exact k

theorem period_zero {G : AdditiveLaws S} (E : InvariantEquiv G) :
    Period E G.zero :=
  E.refl G.zero

theorem period_add {G : AdditiveLaws S} (E : InvariantEquiv G) {u v : S}
    (hu : Period E u) (hv : Period E v) : Period E (G.add u v) := by
  change E.rel G.zero u at hu
  change E.rel G.zero v at hv
  have k := E.shift u hv
  rw [G.add_zero u] at k
  exact E.trans hu k

theorem period_neg {G : AdditiveLaws S} (E : InvariantEquiv G) {u : S}
    (hu : Period E u) : Period E (G.neg u) := by
  change E.rel G.zero u at hu
  have k := E.shift (G.neg u) hu
  rw [G.add_zero (G.neg u), G.neg_add u] at k
  exact E.symm k

def Compatible {G : AdditiveLaws S} (E : InvariantEquiv G) (F : S → S) : Prop :=
  ∀ {x y}, E.rel x y → E.rel (F x) (F y)

theorem compatible_iff_period_differences {G : AdditiveLaws S}
    (E : InvariantEquiv G) (F : S → S) :
    Compatible E F ↔
      ∀ (x v : S), Period E v → Period E (difference G (F x) (F (G.add x v))) := by
  constructor
  · intro h x v hv
    change E.rel G.zero v at hv
    have k := E.shift x hv
    rw [G.add_zero x] at k
    exact (equiv_iff_period E (F x) (F (G.add x v))).mp (h k)
  · intro h x y hxy
    have hv := (equiv_iff_period E x y).mp hxy
    have k := h x (difference G x y) hv
    rw [add_difference_cancel G x y] at k
    exact (equiv_iff_period E (F x) (F y)).mpr k

#print axioms add_difference_cancel
#print axioms equiv_iff_period
#print axioms period_zero
#print axioms period_add
#print axioms period_neg
#print axioms compatible_iff_period_differences

end UCFH.Translation
