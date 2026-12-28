import Deadlines
import Observation

namespace Lift
variable {V A : Type} [DecidableEq V]
-- A job is a lifted point with a first reachable time. Fillers need no deadline.
theorem realize
    (B : Nat) (proj : V → Nat) (start : V → Nat) (pool : Nat → Nat → List V)
    (go charge : A → Nat → Nat) (jobs : A → List V)
    (distinct : ∀ x d, (pool x d).Nodup)
    (label : ∀ x d z, z ∈ pool x d → proj z = x)
    (onset : ∀ x d z, z ∈ pool x d → start z ≤ d)
    (nest : ∀ x d e, d ≤ e → pool x d ⊆ pool x e)
    (scheduled : ∀ x d z a, z ∈ pool x d → d + charge a x ≤ B → z ∈ jobs a)
    (nd : ∀ a, (jobs a).Nodup)
    (order : ∀ a, (jobs a).Pairwise
        (fun y z => start z + charge a (proj z) ≤ start y + charge a (proj y)))
    (fit : ∀ a, Deadline.Fits (fun z => go a (proj z))
        (fun z => start z + charge a (proj z)) pool (jobs a)) :
    ∃ act : A → V → V,
      (∀ a, Function.Injective (act a) ∧ Function.Surjective (act a)) ∧
      ∀ x y, y ∈ pool x 0 → ∀ w, spend go charge x w ≤ B →
      proj (run act y w) = run go x w := by
  have sep : ∀ i j d e z, z ∈ pool i d → z ∈ pool j e → i=j :=
    fun i j d e z h k => (label i d z h).symm.trans (label j e z k)
  have alloc (a : A) := Deadline.allocate _ _ pool distinct sep (jobs a) (nd a) (order a) (fit a)
  let act := fun a => Classical.choose (alloc a)
  have spec (a : A) := Classical.choose_spec (alloc a)
  refine ⟨act,fun a => ⟨(spec a).1,(spec a).2.1⟩,?_⟩
  have mv : ∀ d x y a, y ∈ pool x d → d + charge a x ≤ B →
      act a y ∈ pool (go a x) (d + charge a x) := by
    intro d x y a hy cost
    have dest := (spec a).2.2 y (scheduled x d y a hy cost)
    rw [label x d y hy] at dest
    exact nest _ _ _ (Nat.add_le_add_right (onset x d y hy) _) dest
  intro x y hy w budget
  exact words go charge act B (fun d u v => v ∈ pool u d) proj
    (fun d u v => label u d v) mv w 0 x y hy (by simpa)
#print axioms realize
end Lift
