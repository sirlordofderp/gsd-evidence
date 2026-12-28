import Lean
namespace CSC09.ChannelPrefixes
variable {A O X Y : Type}
def run (step : X → A → X) : X → List A → X
| x, [] => x
| x, a::w => run step (step x a) w

def trace (step : X → A → X) (o : X → O) : X → List A → List O
| x, [] => [o x]
| x, a::w => o x :: trace step o (step x a) w

theorem product_run (p : X → A → X) (q : Y → A → Y) (x : X) (y : Y) (w : List A) :
    run (fun z a => (p z.1 a,q z.2 a)) (x,y) w = (run p x w,run q y w) := by
  induction w generalizing x y with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

theorem trace_eq_iff_prefix_finals (p : X → A → X) (q : Y → A → Y) (ox : X → O)
    (oy : Y → O) (x : X) (y : Y) (w : List A) :
    trace p ox x w = trace q oy y w ↔
      ∀ (u v : List A), w = u ++ v → ox (run p x u) = oy (run q y u) := by
  induction w generalizing x y with
  | nil =>
    constructor
    · intro h u v huv
      cases u with
      | nil => simpa [trace,run] using h
      | cons a l => cases huv
    · intro h
      simpa [trace,run] using h [] [] rfl
  | cons a w ih =>
    simp only [trace,List.cons.injEq,ih]
    constructor
    · rintro ⟨hs,hr⟩ u v hu
      cases u with
      | nil => exact hs
      | cons a' u =>
        obtain ⟨rfl,hh⟩ := List.cons.inj hu
        exact hr _ _ hh
    · intro h
      exact ⟨h [] _ rfl,fun u v g => h (a::u) v (by simp [g])⟩

theorem bounded_channel_agreement (p : X → A → X) (q : Y → A → Y)
    (ox : X → O) (oy : Y → O) (x : X) (y : Y) (n : Nat) :
    (∀ w : List A, w.length ≤ n → trace p ox x w = trace q oy y w) ↔
    (∀ w : List A, w.length ≤ n → ox (run p x w) = oy (run q y w)) := by
  constructor
  · intro ht w hw
    exact (trace_eq_iff_prefix_finals p q ox oy x y w).mp (ht w hw) w [] (by simp)
  · intro hf w hw
    apply (trace_eq_iff_prefix_finals p q ox oy x y w).mpr
    intro u v h
    rw [h,List.length_append] at hw
    exact hf u (by omega)

theorem restricted_menu_counterexample :
    run (fun (_ : Bool) (_ : Unit) => false) true [()] =
      run (fun (_ : Bool) (_ : Unit) => false) false [()] ∧
    trace (fun (_ : Bool) (_ : Unit) => false) id true [()] ≠
      trace (fun (_ : Bool) (_ : Unit) => false) id false [()] := by decide
end CSC09.ChannelPrefixes
