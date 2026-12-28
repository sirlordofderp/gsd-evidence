import SixLabels

namespace Review.History
open GSD31.HiddenCycle
noncomputable section
variable {X Y I : Type}
def lifts (p : X → Y) (K : (X → ℝ) → X → ℝ) (L : (Y → ℝ) → Y → ℝ) :=
  ∀ f, K (f ∘ p) = (L f) ∘ p

theorem powers {p : X → Y} {K : (X → ℝ) → X → ℝ} {L : (Y → ℝ) → Y → ℝ}
    (h : lifts p K L) (n : ℕ) : lifts p K^[n] L^[n] := by
  intro f
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

-- A branch records each observed label and chooses the next operator accordingly.
inductive Plan (Y I : Type) where
  | leaf (reward : Y → ℝ)
  | step (cmd : I) (next : Y → Plan Y I)

variable [Fintype Y] [DecidableEq Y]
def value (p : X → Y) (K : I → (X → ℝ) → X → ℝ) : Plan Y I → X → ℝ
  | .leaf f => f ∘ p
  | .step i next => K i (fun x => ∑ y, if p x = y then value p K (next y) x else 0)

theorem adaptive (p : X → Y) (K : I → (X → ℝ) → X → ℝ)
    (L : I → (Y → ℝ) → Y → ℝ) (h : ∀ i, lifts p (K i) (L i)) (t : Plan Y I) :
    value p K t = value id L t ∘ p := by
  induction t with
  | leaf f => rfl
  | step i next ih =>
    simp only [value,ih,Function.comp_apply,id_eq]
    exact h i (fun z => ∑ y, if z = y then value id L (next y) z else 0)

def proj (x : Bool × Site) := x.1
def reset (a : Bool → Bool → ℝ) (f : Bool × Site → ℝ) (x : Bool × Site) :=
  ∑ b, a x.1 b * f (b,x.2)

theorem reset_lift (a : Bool → Bool → ℝ) :
    lifts proj (reset a) (fun f b => ∑ c, a b c * f c) := by intro f; rfl

theorem generator (d : ℝ) :
    lifts proj (fun f x => Review.Six.gen d (fun b i => f (b,i)) x.1 x.2)
      (fun f b => f (!b) - f b) := by
  intro f
  funext x
  exact Review.Six.visible d f x.1 x.2

#print axioms powers
#print axioms adaptive
#print axioms reset_lift
#print axioms generator
end
end Review.History
