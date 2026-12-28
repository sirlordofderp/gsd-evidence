namespace UCFH.Observation

variable {X Y A B : Type}

def run (step : X → A → X) (s : X) : List A → X
  | [] => s
  | a :: w => run step (step s a) w

/-- A closed relation with equal readouts certifies all finite words. -/
theorem closed (f : X → A → X) (g : Y → A → Y) (p : X → B) (q : Y → B)
    (rel : X → Y → Prop)
    (step : ∀ x y, rel x y → ∀ a, rel (f x a) (g y a))
    (read : ∀ x y, rel x y → p x = q y)
    (x : X) (y : Y) (start : rel x y) (w : List A) :
    p (run f x w) = q (run g y w) := by
  induction w generalizing x y with
  | nil => exact read _ _ start
  | cons a w ih => exact ih _ _ (step _ _ start a)

#print axioms closed
end UCFH.Observation
