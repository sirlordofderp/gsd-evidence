namespace UCFH.StableCover

def run {S A : Type} (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: w => run step (step s a) w

theorem run_append_one {S A : Type} (step : S → A → S) (s : S)
    (w : List A) (a : A) : run step s (w ++ [a]) = step (run step s w) a := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih (step s b)

variable {X A Q Y S : Type}
variable (advance : X → A → X) (good : X → Q → Y → Prop)

def Realizable (S : Type) : Prop :=
  ∃ (encode : X → S) (update : S → A → S) (reply : S → Q → Y),
    ∀ x w q, good (run advance x w) q (reply (run update (encode x) w) q)

def HasCover (S : Type) : Prop :=
  ∃ rel : S → X → Prop,
    (∀ x, ∃ s, rel s x) ∧
    (∀ s q, ∃ y, ∀ x, rel s x → good x q y) ∧
    (∀ s a, ∃ t, ∀ x, rel s x → rel t (advance x a))

theorem machine_to_cover (h : Realizable advance good S) : HasCover advance good S := by
  obtain ⟨enc, upd, rep, ok⟩ := h
  let rel (s : S) (x : X) : Prop :=
    ∃ (x₀ : X) (w : List A), run advance x₀ w = x ∧ run upd (enc x₀) w = s
  refine ⟨rel, ?_, ?_, ?_⟩
  · intro x
    exact ⟨enc x, x, [], rfl, rfl⟩
  · intro s q
    refine ⟨rep s q, ?_⟩
    intro x hx
    obtain ⟨x₀, w, hx₀, hs⟩ := hx
    simpa only [hx₀, hs] using ok x₀ w q
  · intro s a
    refine ⟨upd s a, ?_⟩
    intro x hx
    obtain ⟨x₀, w, hx₀, hs⟩ := hx
    refine ⟨x₀, w ++ [a], ?_, ?_⟩
    · rw [run_append_one, hx₀]
    · rw [run_append_one, hs]

theorem cover_to_machine (h : HasCover advance good S) : Realizable advance good S := by
  obtain ⟨rel, cover, output, transit⟩ := h
  let enc (x : X) := Classical.choose (cover x)
  let rep (s : S) (q : Q) := Classical.choose (output s q)
  let upd (s : S) (a : A) := Classical.choose (transit s a)
  have inv (w : List A) (s : S) (x : X) (hrel : rel s x) :
      rel (run upd s w) (run advance x w) := by
    induction w generalizing s x with
    | nil => exact hrel
    | cons a w ih =>
      exact ih (upd s a) (advance x a) (Classical.choose_spec (transit s a) x hrel)
  refine ⟨enc, upd, rep, ?_⟩
  intro x w q
  exact Classical.choose_spec (output (run upd (enc x) w) q) _
    (inv w (enc x) x (Classical.choose_spec (cover x)))

theorem realization_iff_cover : Realizable advance good S ↔ HasCover advance good S :=
  ⟨machine_to_cover advance good, cover_to_machine advance good⟩

#print axioms run_append_one
#print axioms machine_to_cover
#print axioms cover_to_machine
#print axioms realization_iff_cover

end UCFH.StableCover
