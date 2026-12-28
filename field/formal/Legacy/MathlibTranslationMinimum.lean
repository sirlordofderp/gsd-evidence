import MathlibZModPeriod
import Mathlib.Data.Fintype.Card

namespace UCFH.TranslationMinimum

open UCFH.ZModPeriod
variable {p : ℕ} [NeZero p]
variable {V H C : Type*} [AddCommGroup V] [Module (ZMod p) V]

def same (f : V → H) (x y : V) : Prop :=
  ∀ h : V, f (x + h) = f (y + h)

theorem same_iff_period (f : V → H) (x y : V) :
    same f x y ↔ y - x ∈ periodSubmodule (p := p) f := by
  rw [mem_periodSubmodule]
  have hd (h : V) : (x + h) + (y - x) = y + h := by abel
  constructor
  · intro hs t
    have ht : x + (t - x) = t := by abel
    have hy : y + (t - x) = t + (y - x) := by abel
    have h := hs (t - x)
    rw [ht, hy] at h
    exact h.symm
  · intro hs h
    have hh := hs (x + h)
    rw [hd] at hh
    exact hh.symm

def semanticSetoid (f : V → H) : Setoid V where
  r := same f
  iseqv := ⟨fun _ _ => rfl, fun h t => (h t).symm, fun h₁ h₂ t => (h₁ t).trans (h₂ t)⟩

def State (f : V → H) := Quotient (semanticSetoid f)

def enc (f : V → H) (x : V) : State f := Quotient.mk _ x

theorem enc_eq_iff_period (f : V → H) (x y : V) :
    enc f x = enc f y ↔ y - x ∈ periodSubmodule (p := p) f := by
  constructor
  · intro he
    exact (same_iff_period f x y).mp (Quotient.exact he)
  · intro hp
    exact Quotient.sound ((same_iff_period f x y).mpr hp)

def update (f : V → H) (v : V) : State f → State f :=
  Quotient.lift (fun x => enc f (x + v)) (by
    intro x y h
    apply Quotient.sound
    change ∀ t, f ((x + v) + t) = f ((y + v) + t)
    intro t
    simpa only [add_assoc] using (show same f x y from h) (v + t))

def read (f : V → H) : State f → H :=
  Quotient.lift f (by
    intro x y h
    simpa only [add_zero] using (show same f x y from h) 0)

theorem update_enc (f : V → H) (v x : V) :
    update f v (enc f x) = enc f (x + v) := rfl

theorem read_enc (f : V → H) (x : V) : read f (enc f x) = f x := rfl

theorem exact_codes_collide (f : V → H)
    (code : V → C) (step : V → C → C) (readC : C → H)
    (hstep : ∀ x v, step v (code x) = code (x + v))
    (hread : ∀ x, readC (code x) = f x)
    {x y : V} (h : code x = code y) : same f x y := by
  intro v
  rw [← hread (x + v), ← hread (y + v), ← hstep x v, ← hstep y v, h]

noncomputable def representative (f : V → H) (s : State f) :
    {x : V // enc f x = s} :=
  ⟨Classical.choose (show ∃ x, enc f x = s from
    Quotient.inductionOn s (fun x => ⟨x, rfl⟩)),
   Classical.choose_spec (show ∃ x, enc f x = s from
    Quotient.inductionOn s (fun x => ⟨x, rfl⟩))⟩

theorem representative_codes_injective (f : V → H)
    (code : V → C) (step : V → C → C) (readC : C → H)
    (hs : ∀ x v, step v (code x) = code (x + v))
    (hr : ∀ x, readC (code x) = f x) :
    Function.Injective (fun s : State f => code (representative f s).val) := by
  intro s t h
  have he := exact_codes_collide f code step readC hs hr h
  have heq : enc f (representative f s).val = enc f (representative f t).val := Quotient.sound he
  exact (representative f s).property.symm.trans
    (heq.trans (representative f t).property)

theorem finite_codes_lower_bound (f : V → H) [Fintype (State f)] [Fintype C]
    (code : V → C) (step : V → C → C) (readC : C → H)
    (hs : ∀ x v, step v (code x) = code (x + v))
    (hr : ∀ x, readC (code x) = f x) :
    Fintype.card (State f) ≤ Fintype.card C :=
  Fintype.card_le_of_injective _ (representative_codes_injective f code step readC hs hr)

#print axioms same_iff_period
#print axioms enc_eq_iff_period
#print axioms update_enc
#print axioms read_enc
#print axioms exact_codes_collide
#print axioms representative_codes_injective
#print axioms finite_codes_lower_bound

end UCFH.TranslationMinimum
