import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.ZMod.Basic

namespace UCFH.Filtration

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

def translate (v : G) (g : G → H) : G → H :=
  fun x => g (x + v)

def delta (f : G → H) (v : G) : G → H :=
  fun x => f (x + v) - f x

theorem delta_zero (f : G → H) : delta f 0 = 0 := by
  funext x
  change f (x + 0) - f x = 0
  rw [add_zero, sub_self]

theorem delta_cocycle (f : G → H) (v w : G) :
    delta f (v + w) = delta f v + translate v (delta f w) := by
  funext x
  change f (x + (v + w)) - f x =
    (f (x + v) - f x) + (f ((x + v) + w) - f (x + v))
  rw [← add_assoc x v w,
    add_comm (f (x + v) - f x) (f ((x + v) + w) - f (x + v)),
    sub_add_sub_cancel]

theorem delta_neg (f : G → H) (v : G) :
    delta f (-v) = -translate (-v) (delta f v) := by
  funext x
  change f (x + (-v)) - f x = -(f ((x + (-v)) + v) - f (x + (-v)))
  have cancel : (x + (-v)) + v = x := by simp [add_assoc]
  rw [cancel, neg_sub]

def TranslationClosed (L : AddSubgroup (G → H)) : Prop :=
  ∀ (v : G) {g : G → H}, g ∈ L → translate v g ∈ L

def directions (f : G → H) (L : AddSubgroup (G → H))
    (hc : TranslationClosed L) : AddSubgroup G where
  carrier := {v | delta f v ∈ L}
  zero_mem' := by
    change delta f 0 ∈ L
    rw [delta_zero]
    exact L.zero_mem
  add_mem' := by
    intro v w hv hw
    change delta f v ∈ L at hv
    change delta f w ∈ L at hw
    change delta f (v + w) ∈ L
    rw [delta_cocycle]
    exact L.add_mem hv (hc v hw)
  neg_mem' := by
    intro v hv
    change delta f v ∈ L at hv
    change delta f (-v) ∈ L
    rw [delta_neg]
    exact L.neg_mem (hc (-v) hv)

def translateMember {L : AddSubgroup (G → H)} (hc : TranslationClosed L)
    (v : G) (g : L) : L :=
  ⟨translate v g, hc v g.property⟩

def derivativeMember (f : G → H) {L : AddSubgroup (G → H)}
    {hc : TranslationClosed L} (v : directions f L hc) : L :=
  ⟨delta f v, v.property⟩

def symbolDerivative (f : G → H) {L : AddSubgroup (G → H)}
    (hc : TranslationClosed L) (symbol : L →+ K)
    (hs : ∀ (v : G) (g : L), symbol (translateMember hc v g) = symbol g) :
    directions f L hc →+ K where
  toFun v := symbol (derivativeMember f v)
  map_zero' := by
    have h : derivativeMember f (0 : directions f L hc) = 0 := by
      apply Subtype.ext
      exact delta_zero f
    change symbol (derivativeMember f (0 : directions f L hc)) = 0
    rw [h, map_zero]
  map_add' := by
    intro v w
    have h : derivativeMember f (v + w) =
        derivativeMember f v + translateMember hc (v : G) (derivativeMember f w) := by
      apply Subtype.ext
      exact delta_cocycle f (v : G) (w : G)
    change symbol (derivativeMember f (v + w)) =
      symbol (derivativeMember f v) + symbol (derivativeMember f w)
    rw [h, map_add, hs (v : G) (derivativeMember f w)]

def nextDirections (f : G → H) {L : AddSubgroup (G → H)}
    (hc : TranslationClosed L) (symbol : L →+ K)
    (hs : ∀ (v : G) (g : L), symbol (translateMember hc v g) = symbol g) :
    AddSubgroup (directions f L hc) :=
  (symbolDerivative f hc symbol hs).ker

theorem mem_nextDirections (f : G → H) {L : AddSubgroup (G → H)}
    (hc : TranslationClosed L) (symbol : L →+ K)
    (hs : ∀ (v : G) (g : L), symbol (translateMember hc v g) = symbol g)
    (v : directions f L hc) :
    v ∈ nextDirections f hc symbol hs ↔ symbol (derivativeMember f v) = 0 := by
  change (symbolDerivative f hc symbol hs) v = 0 ↔ _
  rfl

#print axioms delta_cocycle
#print axioms delta_neg
#print axioms directions
#print axioms symbolDerivative
#print axioms mem_nextDirections

end UCFH.Filtration
