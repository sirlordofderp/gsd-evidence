import Mathlib.Tactic
namespace GSD18.DecisionBeliefAlias
abbrev W := Bool × Bool
def color (u : W) : Fin 3 := if u.1 = u.2 then 0 else if u.1 then 1 else 2
def s (u v : W) : ℚ := (if u = v then (1/2 : ℚ) else 0) + 1/8
def l (u v : W) : ℚ := (if u.1 = v.2 then (1/4 : ℚ) else 0) + 1/8
def posterior (u v : W) := s u v / (s u v + l u v)
theorem action_sufficient (u v : W) :
    if color u = color v then l u v ≤ s u v else s u v ≤ l u v := by
  obtain ⟨x,y⟩ := u; obtain ⟨z,t⟩ := v
  cases x <;> cases y <;> cases z <;> cases t <;> norm_num [color, s, l, Prod.mk.injEq] <;> decide
theorem belief_not_sufficient :
    ¬ ∃ decode : Fin 3 → W → ℚ, ∀ u v, decode (color u) v = posterior u v := by
  rintro ⟨d,h⟩
  let u : W := (false,false)
  let w : W := (true,true)
  have eq : color u = color w := by decide
  have neq : posterior u u ≠ posterior w u := by norm_num [posterior,s,l,u,w, Prod.mk.injEq]
  apply neq
  rw [← h, eq, h]
end GSD18.DecisionBeliefAlias
