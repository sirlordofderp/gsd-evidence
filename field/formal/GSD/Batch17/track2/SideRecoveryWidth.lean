import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

namespace GSD17.SideRecoveryWidth

-- A nonconstant suffix supplies one short candidate plus a distinct long
-- candidate per final alphabet symbol. No cache can merge them at that suffix.
theorem common_suffix_lower {A W L : Type} [Fintype A] [Fintype L]
    (candidates : Unit ⊕ A → W) (distinct : Function.Injective candidates)
    (e : W → L) (readAtSuffix : L → W)
    (h : ∀ i, readAtSuffix (e (candidates i)) = candidates i) :
    Fintype.card A + 1 ≤ Fintype.card L := by
  have hi : Function.Injective (fun i => e (candidates i)) := by
    intro i j he
    apply distinct
    exact (h i).symm.trans ((congrArg readAtSuffix he).trans (h j))
  simpa [Nat.add_comm] using Fintype.card_le_of_injective _ hi

abbrev W3 := Bool × Bool × Bool
def shift (v : W3) (b : Bool) : W3 := (v.2.1,v.2.2,b)
def trail (u : W3) : Option Bool :=
  if u.2.2 = u.2.1 ∧ u.2.1 ≠ u.1 then none else some u.2.2
def admitted (v u : W3) : Prop := u = v ∨ u = shift v false ∨ u = shift v true
instance (v u : W3) : Decidable (admitted v u) := by unfold admitted; infer_instance

theorem trailing_separates_candidates : ∀ v u t : W3,
    admitted v u → admitted v t → trail u = trail t → u = t := by decide

end GSD17.SideRecoveryWidth
