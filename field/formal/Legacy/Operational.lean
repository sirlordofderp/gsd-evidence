namespace UCFH.Operational

universe u v w z t

structure Machine (S : Type u) (A : Type v) (Q : Type w) (O : Type z) where
  step : A → S → S
  read : Q → S → O

def runSteps {S : Type u} {A : Type v} (step : A → S → S) :
    List A → S → S
  | [], x => x
  | a :: word, x => runSteps step word (step a x)

def run {S : Type u} {A : Type v} {Q : Type w} {O : Type z}
    (M : Machine S A Q O) (word : List A) (x : S) : S :=
  runSteps M.step word x

section QuotientMachine

variable {S : Type u} {A : Type v} {Q : Type w} {O : Type z}

def BehEq (M : Machine S A Q O) (x y : S) : Prop :=
  ∀ (word : List A) (q : Q), M.read q (run M word x) = M.read q (run M word y)

theorem beh_refl (M : Machine S A Q O) (x : S) : BehEq M x x :=
  fun _ _ => rfl

theorem beh_symm (M : Machine S A Q O) {x y : S}
    (h : BehEq M x y) : BehEq M y x :=
  fun word q => (h word q).symm

theorem beh_trans (M : Machine S A Q O) {x y z₀ : S}
    (h₁ : BehEq M x y) (h₂ : BehEq M y z₀) : BehEq M x z₀ :=
  fun word q => (h₁ word q).trans (h₂ word q)

def behaviorSetoid (M : Machine S A Q O) : Setoid S where
  r := BehEq M
  iseqv := ⟨beh_refl M, beh_symm M, beh_trans M⟩

theorem behavior_step (M : Machine S A Q O) (a : A) {x y : S}
    (h : BehEq M x y) : BehEq M (M.step a x) (M.step a y) :=
  fun word q => h (a :: word) q

def QState (M : Machine S A Q O) := Quotient (behaviorSetoid M)

def qEncode (M : Machine S A Q O) (x : S) : QState M :=
  Quotient.mk (behaviorSetoid M) x

def qStep (M : Machine S A Q O) (a : A) (k : QState M) : QState M :=
  Quotient.lift (fun x => qEncode M (M.step a x))
    (fun x y h => by
      change BehEq M x y at h
      apply Quotient.sound
      change BehEq M (M.step a x) (M.step a y)
      exact behavior_step M a h) k

def qRead (M : Machine S A Q O) (q : Q) (k : QState M) : O :=
  Quotient.lift (M.read q) (fun x y h => by
    change BehEq M x y at h
    exact h [] q) k

def quotientMachine (M : Machine S A Q O) : Machine (QState M) A Q O :=
  ⟨qStep M, qRead M⟩

structure Refines {T : Type t} (M : Machine S A Q O) (N : Machine T A Q O)
    (encode : S → T) : Prop where
  step_ok : ∀ a x, encode (M.step a x) = N.step a (encode x)
  read_ok : ∀ q x, N.read q (encode x) = M.read q x

theorem quotient_refines (M : Machine S A Q O) :
    Refines M (quotientMachine M) (qEncode M) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem run_refines {T : Type t} {M : Machine S A Q O} {N : Machine T A Q O}
    {encode : S → T} (h : Refines M N encode) (word : List A) (x : S) :
    encode (run M word x) = run N word (encode x) := by
  induction word generalizing x with
  | nil => rfl
  | cons a word ih =>
    change encode (run M word (M.step a x)) = run N word (N.step a (encode x))
    rw [ih (M.step a x), h.step_ok a x]

theorem readout_refines {T : Type t} {M : Machine S A Q O} {N : Machine T A Q O}
    {encode : S → T} (h : Refines M N encode) (word : List A) (q : Q) (x : S) :
    N.read q (run N word (encode x)) = M.read q (run M word x) := by
  rw [← run_refines h word x, h.read_ok q (run M word x)]

theorem summary_collisions {T : Type t} {M : Machine S A Q O} {N : Machine T A Q O}
    {encode : S → T} (h : Refines M N encode) {x y : S}
    (same : encode x = encode y) : BehEq M x y := by
  intro word q
  calc
    M.read q (run M word x) = N.read q (run N word (encode x)) :=
      (readout_refines h word q x).symm
    _ = N.read q (run N word (encode y)) :=
      congrArg (fun s => N.read q (run N word s)) same
    _ = M.read q (run M word y) := readout_refines h word q y

end QuotientMachine

section Banks

variable {S : Type u} {A : Type v} {Q₁ : Type w} {Q₂ : Type t} {O : Type z}

def bank (step : A → S → S) (read : Q₁ → S → O) : Machine S A Q₁ O :=
  ⟨step, read⟩

def unionBank (step : A → S → S) (f : Q₁ → S → O) (g : Q₂ → S → O) :
    Machine S A (Sum Q₁ Q₂) O where
  step := step
  read := fun q =>
    match q with
    | Sum.inl left => f left
    | Sum.inr right => g right

theorem bank_union_iff (step : A → S → S) (f : Q₁ → S → O) (g : Q₂ → S → O)
    (x y : S) :
    BehEq (unionBank step f g) x y ↔
      BehEq (bank step f) x y ∧ BehEq (bank step g) x y := by
  constructor
  · intro h
    exact ⟨fun word q => h word (Sum.inl q), fun word q => h word (Sum.inr q)⟩
  · intro h word q
    cases q with
    | inl q₁ => exact h.1 word q₁
    | inr q₂ => exact h.2 word q₂

end Banks

#print axioms behavior_step
#print axioms quotient_refines
#print axioms readout_refines
#print axioms summary_collisions
#print axioms bank_union_iff

end UCFH.Operational
