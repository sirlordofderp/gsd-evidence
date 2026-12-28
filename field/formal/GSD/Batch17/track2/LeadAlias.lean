namespace GSD17.LeadAlias
abbrev W := Bool × Bool × Bool
def prepend (a : Bool) (u : W) : W := (a,u.1,u.2.1)
def lead (w : W) : Option Bool :=
  if w.1 = w.2.1 ∧ w.2.1 ≠ w.2.2 then none else some w.1

theorem witness :
    let u : W := (false,true,false)
    let t : W := (false,true,true)
    u ≠ t ∧ lead u = lead t ∧ prepend false u = prepend false t := by decide

theorem no_decoder (recover : Option Bool → W → W) :
    ¬ ∀ u a, recover (lead u) (prepend a u) = u := by
  intro h
  have h₀ := h (false,true,false) false
  have h₁ := h (false,true,true) false
  exact (by decide : (false,true,false) ≠ (false,true,true)) (h₀.symm.trans h₁)

end GSD17.LeadAlias
