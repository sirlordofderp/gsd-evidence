import Mathlib.Data.Set.Basic

namespace UCFH.PartialStableCover

variable {X A Q O L : Type*}

def runRaw (step : A → X → Option X) : List A → X → Option X
  | [], x => some x
  | a::w, x => (step a x).bind (runRaw step w)

def runCode (update : A → L → L) : List A → L → L
  | [], s => s
  | a::w, s => runCode update w (update a s)

theorem runRaw_append (step : A → X → Option X) (w z : List A) (x : X) :
    runRaw step (w ++ z) x = (runRaw step w x).bind (runRaw step z) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change (step a x).bind (runRaw step (w ++ z)) =
      ((step a x).bind (runRaw step w)).bind (runRaw step z)
    cases h : step a x with
    | none => rfl
    | some y => exact ih y

theorem runCode_append (update : A → L → L) (w z : List A) (s : L) :
    runCode update (w ++ z) s = runCode update z (runCode update w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (update a s)

structure Engine (step : A → X → Option X) (allowed : X → Q → O → Prop) (L : Type*) where
  encode : X → L
  update : A → L → L
  reply : Q → L → O
  legal_correct : ∀ (x : X) (w : List A) (y : X), runRaw step w x = some y →
    ∀ q, allowed y q (reply q (runCode update w (encode x)))

structure Cover (step : A → X → Option X) (allowed : X → Q → O → Prop) (L : Type*) where
  cell : L → Set X
  covers : ∀ x, ∃ s, x ∈ cell s
  update : A → L → L
  reply : Q → L → O
  stable : ∀ a s x y, x ∈ cell s → step a x = some y → y ∈ cell (update a s)
  locally_correct : ∀ s x, x ∈ cell s → ∀ q, allowed x q (reply q s)

def engineCell {step : A → X → Option X} {allowed : X → Q → O → Prop}
    (E : Engine step allowed L) (s : L) : Set X :=
  {y | ∃ x w, runRaw step w x = some y ∧ runCode E.update w (E.encode x) = s}

def toCover {step : A → X → Option X} {allowed : X → Q → O → Prop}
    (E : Engine step allowed L) : Cover step allowed L where
  cell := engineCell E
  covers := fun x => ⟨E.encode x, x, [], rfl, rfl⟩
  update := E.update
  reply := E.reply
  stable := by
    intro a s x y hx ha
    rcases hx with ⟨z,w,hw,hc⟩
    refine ⟨z, w ++ [a], ?_, ?_⟩
    · rw [runRaw_append, hw]
      change (step a x).bind some = some y
      rw [ha]
      rfl
    · rw [runCode_append, hc]
      rfl
  locally_correct := by
    intro s y hy q
    rcases hy with ⟨x,w,hw,hc⟩
    simpa only [hc] using E.legal_correct x w y hw q

theorem cover_run {step : A → X → Option X} {allowed : X → Q → O → Prop}
    (C : Cover step allowed L) (w : List A) (x y : X) (s : L)
    (hx : x ∈ C.cell s) (h : runRaw step w x = some y) :
    y ∈ C.cell (runCode C.update w s) := by
  induction w generalizing x y s with
  | nil =>
    change some x = some y at h
    cases h
    exact hx
  | cons a w ih =>
    change (step a x).bind (runRaw step w) = some y at h
    cases ha : step a x with
    | none => simp [ha, Option.bind] at h
    | some z =>
      simp only [ha, Option.bind] at h
      exact ih z y (C.update a s) (C.stable a s x z hx ha) h

noncomputable def toEngine {step : A → X → Option X} {allowed : X → Q → O → Prop}
    (C : Cover step allowed L) : Engine step allowed L where
  encode := fun x => Classical.choose (C.covers x)
  update := C.update
  reply := C.reply
  legal_correct := by
    intro x w y h q
    exact C.locally_correct _ y
      (cover_run C w x y _ (Classical.choose_spec (C.covers x)) h) q

theorem engine_iff_stable_cover (step : A → X → Option X)
    (allowed : X → Q → O → Prop) :
    Nonempty (Engine step allowed L) ↔ Nonempty (Cover step allowed L) :=
  ⟨fun h => h.elim (fun E => ⟨toCover E⟩), fun h => h.elim (fun C => ⟨toEngine C⟩)⟩

#print axioms runRaw_append
#print axioms toCover
#print axioms cover_run
#print axioms toEngine
#print axioms engine_iff_stable_cover

end UCFH.PartialStableCover
