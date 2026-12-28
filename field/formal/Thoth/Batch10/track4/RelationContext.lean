import Lean
namespace CSC10.RelationContext
abbrev Rel (X : Type) := X → X → Prop
def comp {X : Type} (p q : Rel X) (x y : X) := ∃ z, p x z ∧ q z y
inductive Ctx (X : Type)
| hole | rev (a : Ctx X) | before (r : Rel X) (a : Ctx X)
| afterC (a : Ctx X) (r : Rel X) | meet (a : Ctx X) (r : Rel X)

def eval {X : Type} : Ctx X → Rel X → Rel X
| .hole, h => h
| .rev a, h => fun x y => eval a h y x
| .before r a, h => comp r (eval a h)
| .afterC a r, h => comp (eval a h) r
| .meet a r, h => fun x y => eval a h x y ∧ r x y

theorem substitutable {X : Type} (c : Ctx X) {p q : Rel X}
    (same : ∀ x y, p x y ↔ q x y) : eval c p = eval c q := by
  have e : p = q := funext fun x => funext fun y => propext (same x y)
  rw [e]

def p : Rel Bool := fun x y => x = false ∧ y = true
def q : Rel Bool := fun _ _ => False
def t : Rel Bool := fun x y => x = true ∧ y = false
theorem endpoint_match : p false false ↔ q false false := by simp [p,q]
theorem composed_difference : comp p t false false ∧ ¬ comp q t false false := by
  exact ⟨⟨true,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,fun ⟨_,hf,_⟩ => hf⟩
theorem singleton_no_difference {X : Type} (a : X) (unique : ∀ x, x = a)
    {p q : Rel X} (h : p a a ↔ q a a) (c : Ctx X) : eval c p = eval c q := by
  apply substitutable
  intro x y
  rw [unique x, unique y]
  exact h
end CSC10.RelationContext
