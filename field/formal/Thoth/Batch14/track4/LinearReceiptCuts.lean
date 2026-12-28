import Lean

namespace CSC14.LinearReceiptCuts

abbrev World (V : Type) := V → Bool
def delta {V : Type} (x y : World V) : World V := fun v => xor (x v) (y v)
def zero {V : Type} : World V := fun _ => false
def Additive {V : Type} (r : World V → Bool) : Prop :=
  ∀ x y, r (delta x y) = xor (r x) (r y)

theorem at_zero {V : Type} {r : World V → Bool} (hr : Additive r) : r zero = false := by
  have h := hr zero zero
  change r zero = xor (r zero) (r zero) at h
  cases e : r zero <;> simp [e] at *

def hamming {V : Type} (rows : List (World V → Bool)) (x y : World V) : Nat :=
  (rows.filter fun r => xor (r x) (r y)).length

def weight {V : Type} (rows : List (World V → Bool)) (h : World V) : Nat :=
  (rows.filter fun r => r h).length

theorem hamming_delta {V : Type} (rows : List (World V → Bool))
    (lin : ∀ r ∈ rows, Additive r) (x y : World V) :
    hamming rows x y = weight rows (delta x y) := by
  unfold hamming weight
  congr 1
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hn := lin r (by simp)
    have ht := ih (fun p hp => lin p (by simp [hp]))
    simp only [List.filter_cons, hn x y, ht]

theorem pair_bound_iff {V : Type} (rows : List (World V → Bool))
    (lin : ∀ r ∈ rows, Additive r) (t : World V → Bool) (lt : Additive t) (k : Nat) :
    (∀ x y, t x ≠ t y → k < hamming rows x y) ↔
    (∀ h, t h = true → k < weight rows h) := by
  have zd (h : World V) : delta zero h = h := by
    funext v
    change xor false (h v) = h v
    cases h v <;> rfl
  constructor
  · intro h y hy
    have hn : t zero ≠ t y := by rw [at_zero lt,hy]; decide
    simpa [hamming_delta rows lin,zd] using h zero y hn
  · intro h x y hxy
    rw [hamming_delta rows lin]
    apply h
    rw [lt x y]
    cases e : t x <;> cases f : t y <;> simp_all

def edge {V : Type} (p : V × V) (x : World V) : Bool := xor (x p.1) (x p.2)

theorem edge_additive {V : Type} (p : V × V) : Additive (edge p) := by
  intro x y
  unfold edge delta
  cases x p.1 <;> cases x p.2 <;> cases y p.1 <;> cases y p.2 <;> rfl

-- Count occurrences, including repeated edges, crossing the indicated cut.
def crossings {V : Type} (es : List (V × V)) (side : World V) : Nat :=
  (es.filter fun p => side p.1 != side p.2).length

theorem weight_is_cut {V : Type} (es : List (V × V)) (h : World V) :
    weight (es.map edge) h = crossings es h := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    unfold weight crossings at *
    simp only [List.map_cons,List.filter_cons, edge]
    have rule (a b : Bool) : xor a b = (a != b) := by cases a <;> cases b <;> rfl
    by_cases ok : (h p.1 != h p.2) = true <;> simp [rule,ok,ih]

end CSC14.LinearReceiptCuts
