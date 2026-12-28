namespace CSC11.ScopeMorphism
variable {S T A O : Type}
def run (d : S → A → S) (s : S) : List A → S
  | [] => s
  | a::w => run d (d s a) w
def indist (d : S → A → S) (o : S → O) (s t : S) := ∀ w, o (run d s w) = o (run d t w)
theorem commute_words (d : S → A → S) (e : T → A → T) (p : S → T)
    (h : ∀ s a, p (d s a) = e (p s) a) (s : S) (w : List A) :
    p (run d s w) = run e (p s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simpa [run, h] using ih (d s a)
theorem behavior_kernel (d : S → A → S) (e : T → A → T) (p : S → T)
    (o : T → O) (h : ∀ s a, p (d s a) = e (p s) a)
    (sep : ∀ u v, indist e o u v → u = v) (s t : S) :
    indist d (fun x => o (p x)) s t ↔ p s = p t := by
  constructor
  · intro he
    apply sep
    intro w
    simpa [commute_words d e p h] using he w
  · intro eqp w
    simp only [commute_words d e p h, eqp]
end CSC11.ScopeMorphism
