import Lean
namespace CSC09.SignedWalk
variable {A X : Type}
inductive Expr (A : Type)
| atom (a : A)
| join (p q : Expr A)
| rev (p : Expr A)

def norm : Expr A → Bool → List (A × Bool)
| .atom a, b => [(a,b)]
| .join p q, false => norm p false ++ norm q false
| .join p q, true => norm q true ++ norm p true
| .rev p, b => norm p (!b)

def eval (edge : A → X → X → Prop) : Expr A → X → X → Prop
| .atom a, x, y => edge a x y
| .join p q, x, y => ∃ z, eval edge p x z ∧ eval edge q z y
| .rev p, x, y => eval edge p y x

def walk (edge : A → X → X → Prop) : List (A × Bool) → X → X → Prop
| [], x, y => x = y
| (a,b)::w, x, y => ∃ z, (if b then edge a z x else edge a x z) ∧ walk edge w z y

theorem split (e : A → X → X → Prop) (u v : List (A × Bool)) (x y : X) :
    walk e (u ++ v) x y ↔ ∃ z, walk e u x z ∧ walk e v z y := by
  induction u generalizing x with
  | nil => simp [walk]
  | cons h t ih =>
    obtain ⟨a,b⟩ := h
    simp only [List.cons_append, walk]
    constructor
    · rintro ⟨k,hk,hh⟩
      obtain ⟨z,hz,hr⟩ := (ih k).mp hh
      exact ⟨z,⟨k,hk,hz⟩,hr⟩
    · rintro ⟨z,⟨k,hk,hz⟩,hr⟩
      exact ⟨k,hk,(ih k).mpr ⟨z,hz,hr⟩⟩

theorem normalization (e : A → X → X → Prop) (p : Expr A) (b : Bool) (x y : X) :
    walk e (norm p b) x y ↔ (if b then eval e p y x else eval e p x y) := by
  induction p generalizing b x y with
  | atom a => cases b <;> simp [norm,walk,eval]
  | rev p ih => cases b <;> simp [norm,eval,ih]
  | join p q ip iq =>
    cases b
    · simp [norm,split,ip,iq,eval]
    · simp only [norm,split,ip,iq,eval,if_true]
      constructor <;> rintro ⟨z,h₁,h₂⟩ <;> exact ⟨z,h₂,h₁⟩

theorem equal_normal_words (e : A → X → X → Prop) {p q : Expr A}
    (h : norm p false = norm q false) (x y : X) : eval e p x y ↔ eval e q x y := by
  have hp := normalization e p false x y
  have hq := normalization e q false x y
  rw [h] at hp
  exact hp.symm.trans hq
end CSC09.SignedWalk
