import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Function

/- T020 second paragraph: time-homogeneous representative update for a fixed
initial horizon. The H-row equivalence need not be a congruence. -/
namespace GSD6.Horizon
variable {X A V K : Type}

def run (s : A → X → X) : List A → X → X
  | [], x => x
  | a::w, x => run s w (s a x)

def row (s : A → X → X) (f : X → V) (H : Nat) (x : X)
    (w : {w : List A // w.length ≤ H}) : V := f (run s w.1 x)
abbrev R (s : A → X → X) (f : X → V) (H : Nat) := Set.range (row s f H)
def enc (s : A → X → X) (f : X → V) (H : Nat) (x : X) : R s f H :=
  ⟨row s f H x,x,rfl⟩
noncomputable def rep (s : A → X → X) (f : X → V) (H : Nat) (r : R s f H) : X :=
  Classical.choose r.2
private theorem rep_ok (s : A → X → X) (f : X → V) (H : Nat) (r : R s f H) :
    row s f H (rep s f H r) = r.1 := Classical.choose_spec r.2
noncomputable def step (s : A → X → X) (f : X → V) (H : Nat) (a : A) (r : R s f H) : R s f H :=
  enc s f H (s a (rep s f H r))

def Exact (s : A → X → X) (f : X → V) (H : Nat) (init : X → K)
    (next : A → K → K) (out : K → V) : Prop :=
  ∀ x w, w.length ≤ H → out (run next w (init x)) = f (run s w x)

theorem attained (s : A → X → X) (f : X → V) (H : Nat) :
    Exact s f H (enc s f H) (step s f H) (fun r => f (rep s f H r)) := by
  intro x w hw
  have aux : ∀ (v : List A) (r : R s f H) (z : X),
      (∀ u : List A, u.length ≤ v.length → f (run s u (rep s f H r)) = f (run s u z)) →
      v.length ≤ H → f (rep s f H (run (step s f H) v r)) = f (run s v z) := by
    intro v
    induction v with
    | nil => intro r z e _; exact e [] (by simp)
    | cons a v ih =>
      intro r z e hv
      change f (rep s f H (run (step s f H) v (step s f H a r))) = f (run s v (s a z))
      apply ih
      · intro u hu
        have uh : u.length ≤ H := by simp only [List.length_cons] at hv; omega
        have hrep := congrFun (rep_ok s f H (step s f H a r)) ⟨u,uh⟩
        change f (run s u (rep s f H (step s f H a r))) = f (run s u (s a (rep s f H r))) at hrep
        exact hrep.trans (e (a::u) (by simp; omega))
      · simp only [List.length_cons] at hv; omega
  apply aux w (enc s f H x) x _ hw
  intro u hu
  exact congrFun (rep_ok s f H (enc s f H x)) ⟨u,hu.trans hw⟩

theorem lower_bound (s : A → X → X) (f : X → V) (H : Nat) (init : X → K)
    (next : A → K → K) (out : K → V) [Fintype K] [Fintype (R s f H)]
    (h : Exact s f H init next out) : Fintype.card (R s f H) ≤ Fintype.card K := by
  apply Fintype.card_le_of_injective (fun r => init (rep s f H r))
  intro r t same
  apply Subtype.ext
  rw [← rep_ok s f H r, ← rep_ok s f H t]
  funext w
  change f (run s w.1 (rep s f H r)) = f (run s w.1 (rep s f H t))
  exact (h _ _ w.2).symm.trans ((congrArg (fun k => out (run next w.1 k)) same).trans (h _ _ w.2))

#print axioms attained
#print axioms lower_bound
end GSD6.Horizon
