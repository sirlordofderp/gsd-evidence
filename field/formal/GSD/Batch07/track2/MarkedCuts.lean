import Mathlib.Tactic

namespace GSD07.MarkedCuts
variable {V E G : Type} [Fintype E] [Group G]
def reading (g : V → G) (i j : V) := (g i)⁻¹ * g j
noncomputable def distance (L R : E → V) (g h : V → G) : ℕ := by
  classical exact (Finset.univ.filter fun e => reading g (L e) (R e) ≠ reading h (L e) (R e)).card
noncomputable def cutSize (L R : E → V) (S : Set V) : ℕ := by
  classical exact (Finset.univ.filter fun e => ¬(L e ∈ S ↔ R e ∈ S)).card

theorem reading_eq (g h : V → G) (i j : V) :
    reading g i j = reading h i j ↔ h i * (g i)⁻¹ = h j * (g j)⁻¹ := by
  unfold reading
  constructor
  · intro e
    have w := congrArg (fun x => h i * x * (g j)⁻¹) e
    simpa [mul_assoc] using w
  · intro e
    have w := congrArg (fun x => (h i)⁻¹ * x * g j) e
    simpa [mul_assoc] using w

/-- Equality of the two lower-bound predicates is equality of their distance thresholds;
the elements of E are individual occurrences, including repetitions. -/
theorem every_threshold (L R : E → V) (s t : V) (k : ℕ) (a : G) (ha : a ≠ 1) :
    (∀ g h : V → G, reading g s t ≠ reading h s t → k ≤ distance L R g h) ↔
    (∀ S : Set V, s ∈ S → t ∉ S → k ≤ cutSize L R S) := by
  classical
  constructor
  · intro hd S hs ht
    let g : V → G := fun _ => 1
    let h : V → G := fun v => if v ∈ S then a else 1
    have e := hd g h (by simpa [reading_eq,g,h,hs,ht] using ha)
    have eq : distance L R g h = cutSize L R S := by
      unfold distance cutSize
      congr 1
      ext i
      by_cases hl : L i ∈ S <;> by_cases hr : R i ∈ S <;>
        simp [reading_eq,g,h,hl,hr,ha,Ne.symm ha]
    rwa [←eq]
  · intro hc g h diff
    let f := fun v => h v * (g v)⁻¹
    let S : Set V := {v | f v = f s}
    have hst : f s ≠ f t := fun e => diff ((reading_eq ..).2 e)
    apply (hc S rfl (fun e => hst (Eq.symm e))).trans
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ,true_and] at he ⊢
    intro heq
    apply he
    change (f (L e) = f s ↔ f (R e) = f s)
    rw [show f (L e) = f (R e) from (reading_eq ..).1 heq]
end GSD07.MarkedCuts
