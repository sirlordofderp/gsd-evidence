import MathlibOperationalMinimum
import Mathlib.Order.CompleteLattice

namespace UCFH.FloorLaw

open UCFH.Operational UCFH.OperationalMinimum

variable {S A A₁ A₂ Q Q₁ Q₂ O : Type*}

def restrict (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q) :
    Machine S A₁ Q₁ O :=
  ⟨M.step ∘ act, M.read ∘ ask⟩

theorem run_restrict (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q)
    (w : List A₁) (x : S) :
    run (restrict M act ask) w x = run M (w.map act) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (M.step (act a) x)

theorem behavior_restrict (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q)
    {x y : S} (h : BehEq M x y) : BehEq (restrict M act ask) x y := by
  intro w q
  change M.read (ask q) (run (restrict M act ask) w x) =
    M.read (ask q) (run (restrict M act ask) w y)
  rw [run_restrict, run_restrict]
  exact h (w.map act) (ask q)

def project (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q) :
    QState M → QState (restrict M act ask) :=
  Quotient.lift (qEncode (restrict M act ask)) (by
    intro x y h
    exact (qEncode_eq_iff _ _ _).mpr (behavior_restrict M act ask h))

theorem project_encode (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q) (x : S) :
    project M act ask (qEncode M x) = qEncode (restrict M act ask) x := rfl

theorem project_surj (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q) :
    Function.Surjective (project M act ask) := by
  intro t
  rcases qEncode_surjective (restrict M act ask) t with ⟨x,rfl⟩
  exact ⟨qEncode M x, rfl⟩

theorem project_update (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q)
    (a : A₁) (s : QState M) :
    project M act ask (qStep M (act a) s) =
      qStep (restrict M act ask) a (project M act ask s) := by
  rcases qEncode_surjective M s with ⟨x,rfl⟩
  rfl

theorem project_read (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q)
    (q : Q₁) (s : QState M) :
    qRead (restrict M act ask) q (project M act ask s) = qRead M (ask q) s := by
  rcases qEncode_surjective M s with ⟨x,rfl⟩
  rfl

theorem project_comp (M : Machine S A Q O) (a₁ : A₁ → A) (q₁ : Q₁ → Q)
    (a₂ : A₂ → A₁) (q₂ : Q₂ → Q₁) :
    project (restrict M a₁ q₁) a₂ q₂ ∘ project M a₁ q₁ =
      project M (a₁ ∘ a₂) (q₁ ∘ q₂) := by
  funext s
  rcases qEncode_surjective M s with ⟨x,rfl⟩
  rfl

theorem exact_state_floor_mono (M : Machine S A Q O) (act : A₁ → A) (ask : Q₁ → Q)
    [Fintype (QState M)] [Fintype (QState (restrict M act ask))] :
    Fintype.card (QState (restrict M act ask)) ≤ Fintype.card (QState M) :=
  Fintype.card_le_of_surjective _ (project_surj M act ask)

theorem fiber_patch_lower {C₁ C₂ P : Type*} (projectState : C₂ → C₁)
    (patch : C₂ → P) (decode : C₁ → P → C₂)
    (h : ∀ x, decode (projectState x) (patch x) = x) (s : C₁)
    [Fintype {x : C₂ // projectState x = s}] [Fintype P] :
    Fintype.card {x : C₂ // projectState x = s} ≤ Fintype.card P := by
  apply Fintype.card_le_of_injective (fun x : {x : C₂ // projectState x = s} => patch x.val)
  intro x y hp
  apply Subtype.ext
  change patch x.val = patch y.val at hp
  have hx := h x.val
  have hy := h y.val
  rw [x.property, hp] at hx
  rw [y.property] at hy
  exact hx.symm.trans hy

theorem fiber_patch_attain {C₁ C₂ P : Type*} (projectState : C₂ → C₁)
    (enc : ∀ s, {x : C₂ // projectState x = s} ↪ P) (default : C₂) :
    ∃ (patch : C₂ → P) (decode : C₁ → P → C₂),
      ∀ x, decode (projectState x) (patch x) = x := by
  classical
  let patch : C₂ → P := fun x => enc (projectState x) ⟨x,rfl⟩
  let decode : C₁ → P → C₂ := fun s p =>
    if h : ∃ x : {x : C₂ // projectState x = s}, enc s x = p then
      (Classical.choose h).val else default
  refine ⟨patch, decode, ?_⟩
  intro x
  have hh : ∃ y : {y : C₂ // projectState y = projectState x}, enc (projectState x) y = patch x :=
    ⟨⟨x,rfl⟩, rfl⟩
  change (if h : ∃ y : {y : C₂ // projectState y = projectState x},
    enc (projectState x) y = patch x then (Classical.choose h).val else default) = x
  rw [dif_pos hh]
  have he : Classical.choose hh = (⟨x,rfl⟩ : {y : C₂ // projectState y = projectState x}) :=
    (enc (projectState x)).injective (Classical.choose_spec hh)
  exact congrArg Subtype.val he

section OrderedCosts

variable {R Task : Type*} {Cost Error : Type*} [CompleteLattice Cost] [Preorder Error]

def floorOf (cost : R → Cost) (feasible : Set R) : Cost :=
  sInf (cost '' feasible)

theorem floor_antitone_feasible (cost : R → Cost) {small large : Set R}
    (h : small ⊆ large) : floorOf cost large ≤ floorOf cost small :=
  sInf_le_sInf (Set.image_subset _ h)

def contract (allowed : Set R) (tasks : Set Task) (limit : Error)
    (err : R → Task → Error) : Set R :=
  {r | r ∈ allowed ∧ ∀ t ∈ tasks, err r t ≤ limit}

theorem floor_mono_contract (cost : R → Cost) (err : R → Task → Error)
    {rStrong rWeak : Set R} {tWeak tStrong : Set Task} {eStrong eWeak : Error}
    (hr : rStrong ⊆ rWeak) (ht : tWeak ⊆ tStrong) (he : eStrong ≤ eWeak) :
    floorOf cost (contract rWeak tWeak eWeak err) ≤
      floorOf cost (contract rStrong tStrong eStrong err) := by
  apply floor_antitone_feasible cost
  intro r h
  exact ⟨hr h.1, fun t ht' => (h.2 t (ht ht')).trans he⟩

#print axioms floor_mono_contract

end OrderedCosts

#print axioms behavior_restrict
#print axioms project_surj
#print axioms project_comp
#print axioms exact_state_floor_mono
#print axioms fiber_patch_lower
#print axioms fiber_patch_attain

end UCFH.FloorLaw
