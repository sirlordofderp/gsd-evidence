import Lean
namespace CSC06.Route

inductive Tree (Q O : Type) where
| leaf : O → Tree Q O
| ask : Q → Tree Q O → Tree Q O → Tree Q O

abbrev Hist (Q : Type) := List (Q × Bool)

/-- Histories newest-first. Cost, scope and admission are external predicates on the actual prefix. -/
def replay (bit : W → Q → Bool) (ok : W → Hist Q → Q → Prop) (goal : W → O)
    (w : W) : Tree Q O → Hist Q → Prop
  | .leaf o, _ => o = goal w
  | .ask q l r, h => ok w h q ∧
      (if bit w q then replay bit ok goal w r ((q,true)::h)
                  else replay bit ok goal w l ((q,false)::h))

def check (bit : W → Q → Bool) (ok : W → Hist Q → Q → Prop) (goal : W → O) :
    Tree Q O → (W → Prop) → Hist Q → Prop
  | .leaf o, s, _ => ∀ w, s w → o = goal w
  | .ask q l r, s, h => (∀ w, s w → ok w h q) ∧
      check bit ok goal l (fun w => s w ∧ bit w q = false) ((q,false)::h) ∧
      check bit ok goal r (fun w => s w ∧ bit w q = true) ((q,true)::h)

theorem check_iff_all_routes (bit : W → Q → Bool) (ok : W → Hist Q → Q → Prop)
    (goal : W → O) (t : Tree Q O) (s : W → Prop) (h : Hist Q) :
    check bit ok goal t s h ↔ ∀ w, s w → replay bit ok goal w t h := by
  induction t generalizing s h with
  | leaf => rfl
  | ask q l r hl hr =>
    simp only [check, hl, hr, replay]
    constructor
    · rintro ⟨hOk, hL, hR⟩ w hw
      refine ⟨hOk w hw, ?_⟩
      cases hb : bit w q with
      | false => exact hL w ⟨hw,hb⟩
      | true => exact hR w ⟨hw,hb⟩
    · intro H
      refine ⟨fun w hw => (H w hw).1, ?_, ?_⟩
      · rintro w ⟨hw, hb⟩; simpa only [hb, Bool.false_eq_true, if_false] using (H w hw).2
      · rintro w ⟨hw, hb⟩; simpa only [hb, if_true] using (H w hw).2

/-- Ordered (probe,response) route under a completed table for a single world. -/
def path (bit : Q → Bool) : Tree Q O → List (Q × Bool)
  | .leaf _ => []
  | .ask q l r => (q, bit q) :: (if bit q then path bit r else path bit l)

theorem path_equal_iff_used (a b : Q → Bool) (t : Tree Q O) :
    path a t = path b t ↔ ∀ cell ∈ path a t, a cell.1 = b cell.1 := by
  induction t with
  | leaf => simp [path]
  | ask q l r hl hr =>
    cases ha : a q <;> cases hb : b q <;> simp [path, ha, hb, hl, hr]

theorem differs_on_reached_cell {a b : Q → Bool} {t : Tree Q O} {q : Q} {v : Bool}
    (visited : (q,v) ∈ path a t) (changed : a q ≠ b q) : path a t ≠ path b t :=
  fun same => changed ((path_equal_iff_used a b t).mp same (q,v) visited)

/-- A changed route can preserve a fixed tree's goal: both reachable leaves answer 0. -/
theorem reroute_not_failure :
    let t : Tree Unit Nat := .ask () (.leaf 0) (.leaf 0)
    let old : Unit → Unit → Bool := fun _ _ => false
    let new : Unit → Unit → Bool := fun _ _ => true
    let ok : Unit → Hist Unit → Unit → Prop := fun _ _ _ => True
    (path (old ()) t ≠ path (new ()) t) ∧
    replay old ok (fun _ => 0) () t [] ∧ replay new ok (fun _ => 0) () t [] := by
  simp [path,replay]

end CSC06.Route
