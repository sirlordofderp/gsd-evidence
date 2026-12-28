import Lean

/- Integer prefix potentials: undirected connectivity of the received differences
is exactly the information needed for a single target difference. -/
namespace GSD.B20.IntervalComponent

inductive Joined {V : Type} (E : V → V → Prop) : V → V → Prop where
  | refl (a) : Joined E a a
  | edge {a b} : E a b → Joined E a b
  | symm {a b} : Joined E a b → Joined E b a
  | trans {a b c} : Joined E a b → Joined E b c → Joined E a c

def SameData {V : Type} (E : V → V → Prop) (p q : V → Int) : Prop :=
  ∀ i j, E i j → p j - p i = q j - q i

theorem difference_preserved {V : Type} {E : V → V → Prop} {p q : V → Int}
    (h : SameData E p q) {a b} (path : Joined E a b) : p b - p a = q b - q a := by
  induction path with
  | refl => omega
  | edge he => exact h _ _ he
  | symm _ ih => omega
  | trans _ _ ih₁ ih₂ => omega

/-- Indistinguishable alternative for *each* normalized true source, not merely
one pair of counterexample sources. Renormalization preserves the origin. -/
theorem shifted_world {V : Type} {E : V → V → Prop} (o a b : V) (p : V → Int)
    (hp : p o = 0) (dis : ¬ Joined E a b) :
    ∃ q : V → Int, q o = 0 ∧ SameData E p q ∧ p b - p a ≠ q b - q a := by
  let bump : V → Int := fun i => @ite Int (Joined E a i) (Classical.propDecidable _) 1 0
  let q : V → Int := fun i => p i + bump i - bump o
  refine ⟨q, ?_, ?_, ?_⟩
  · simp [q, hp]
  · intro i j he
    have eq : Joined E a i ↔ Joined E a j :=
      ⟨fun hi => .trans hi (.edge he), fun hj => .trans hj (.symm (.edge he))⟩
    have same : bump i = bump j := by
      by_cases h : Joined E a i
      · simp [bump, h, eq.mp h]
      · have hj : ¬ Joined E a j := fun k => h (eq.mpr k)
        simp [bump, h, hj]
    dsimp [q]
    omega
  · have ha : bump a = 1 := if_pos (.refl _)
    have hb : bump b = 0 := if_neg dis
    dsimp [q]
    omega

theorem identified_iff_joined {V : Type} {E : V → V → Prop} (o a b : V)
    (p : V → Int) (hp : p o = 0) :
    (∀ q : V → Int, q o = 0 → SameData E p q → p b - p a = q b - q a) ↔ Joined E a b := by
  constructor
  · intro sound
    exact Classical.byContradiction fun dis => by
      obtain ⟨q, hq, hd, ne⟩ := shifted_world o a b p hp dis
      exact ne (sound q hq hd)
  · intro path _ _ data
    exact difference_preserved data path

end GSD.B20.IntervalComponent
