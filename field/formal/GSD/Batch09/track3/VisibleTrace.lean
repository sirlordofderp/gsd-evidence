namespace GSD9.VisibleTrace
variable {α : Type}
def trace (protect : α → Bool) (s : α) : List α → List α
  | [] => [s]
  | p :: ps => s :: trace protect (if protect p then p else s) ps

theorem rejected_step (protect : α → Bool) (s p : α) (ps : List α)
    (h : protect p = false) : trace protect s (p :: ps) = s :: trace protect s ps := by
  simp [trace,h]

theorem accepted_step (protect : α → Bool) (s p : α) (ps : List α)
    (h : protect p = true) : trace protect s (p :: ps) = s :: trace protect p ps := by
  simp [trace,h]

theorem all_visible_protected (protect : α → Bool) (ps : List α) :
    ∀ s : α, protect s = true → ∀ z ∈ trace protect s ps, protect z = true := by
  induction ps with
  | nil =>
    intro s hs z hz
    have h : z = s := by simpa [trace,List.mem_cons] using hz
    simpa [h] using hs
  | cons p ps ih =>
    intro s hs z hz
    simp only [trace,List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hs
    · apply ih _ _ _ hz
      cases hp : protect p <;> simp [hp, hs]

/-- Initial and terminal values match yet the middle protected observation fails. -/
theorem endpoint_counterexample :
    [true,false,true].head? = some true ∧ ([true,false,true] : List Bool).getLast? = some true ∧
      false ∈ [true,false,true] ∧ trace id true [false,true] = [true,true,true] := by decide
end GSD9.VisibleTrace
