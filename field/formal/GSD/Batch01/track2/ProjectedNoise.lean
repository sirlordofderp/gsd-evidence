-- Ω50 C49/G5, exact stochastic quotient with additive binary drift.
-- No assumption of uniform noise, independent coordinates, or Fourier data.
namespace GSD.Omega50.ProjectedNoise

abbrev V (n : Nat) := Fin n → Bool
def zero (n : Nat) : V n := fun _ => false
def plus (x y : V n) : V n := fun i => xor (x i) (y i)

theorem plus_zero (x : V n) : plus x (zero n) = x := by
  funext i; cases h : x i <;> simp [plus, zero, h, xor]

theorem plus_self (x : V n) : plus x x = zero n := by
  funext i; cases h : x i <;> simp [plus, zero, h, xor]

theorem plus_assoc (x y z : V n) : plus (plus x y) z = plus x (plus y z) := by
  funext i; cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp [plus,hx,hy,hz,xor]

theorem plus_cancel (x y : V n) : plus x (plus x y) = y := by
  funext i; cases hx : x i <;> cases hy : y i <;> simp [plus,hx,hy,xor]

abbrev Additive (f : V n → V d) := ∀ x y, f (plus x y) = plus (f x) (f y)
theorem map_zero {f : V n → V d} (hf : Additive f) : f (zero n) = zero d := by
  calc
    f (zero n) = f (plus (zero n) (zero n)) := congrArg f (plus_self _).symm
    _ = plus (f (zero n)) (f (zero n)) := hf _ _
    _ = zero d := plus_self _

def Stable (noise : V d → M) (h : V d) : Prop := ∀ y, noise (plus y h) = noise y
theorem stable_zero (noise : V d → M) : Stable noise (zero d) := by
  intro y; rw [plus_zero]
theorem stable_plus {noise : V d → M} {u v : V d}
    (hu : Stable noise u) (hv : Stable noise v) : Stable noise (plus u v) := by
  intro y; rw [← plus_assoc, hv, hu]

def row (drift : V n → V d) (noise : V d → M) (x : V n) (y : V d) :=
  noise (plus y (drift x))

def rowFactors (R : V n → V d) (drift : V n → V d) (noise : V d → M) : Prop :=
  ∃ reduced : V d → V d → M, ∀ x, reduced (R x) = row drift noise x

-- A fixed validity predicate can express a normalized finite probability mass
-- function. The conclusion inherits it from the original translated rows.
theorem factor_via_section {R drift : V n → V d} {noise : V d → M}
    (radd : Additive R) (badd : Additive drift)
    (sectionMap : V d → V n) (hsec : ∀ q, R (sectionMap q) = q)
    (invariant : ∀ h, R h = zero d → Stable noise (drift h)) :
    ∀ x, row drift noise (sectionMap (R x)) = row drift noise x := by
  intro x
  let s := sectionMap (R x)
  have hs : R s = R x := hsec _
  have hker : R (plus x s) = zero d := by rw [radd, hs, plus_self]
  have stab := invariant _ hker
  have jump : drift s = plus (drift x) (drift (plus x s)) := by
    rw [badd, plus_cancel]
  funext y
  change noise (plus y (drift s)) = noise (plus y (drift x))
  rw [jump, ← plus_assoc]
  exact stab _

theorem quotient_iff_kernel_stable {R drift : V n → V d} {noise : V d → M}
    (radd : Additive R) (badd : Additive drift)
    (onto : ∀ q, ∃ x, R x = q) :
    rowFactors R drift noise ↔ ∀ h, R h = zero d → Stable noise (drift h) := by
  constructor
  · rintro ⟨Q, hQ⟩ h hk y
    have same : R h = R (zero n) := hk.trans (map_zero radd).symm
    have rows := (hQ h).symm.trans ((congrArg Q same).trans (hQ (zero n)))
    have atY := congrFun rows y
    simpa [row, map_zero badd, plus_zero] using atY
  · intro h
    let s := fun q => Classical.choose (onto q)
    have hs : ∀ q, R (s q) = q := fun q => Classical.choose_spec (onto q)
    exact ⟨fun q => row drift noise (s q), factor_via_section radd badd s hs h⟩

theorem all_reduced_rows_valid {X Y : Type} {R : X → Y} {RowType : Type}
    {rows : X → RowType} {Q : Y → RowType} {P : RowType → Prop}
    (onto : ∀ y, ∃ x, R x = y) (fac : ∀ x, Q (R x) = rows x)
    (valid : ∀ x, P (rows x)) : ∀ y, P (Q y) := by
  intro y; obtain ⟨x,hx⟩ := onto y; rw [← hx, fac]; exact valid x

#print axioms quotient_iff_kernel_stable
#print axioms factor_via_section
end GSD.Omega50.ProjectedNoise
