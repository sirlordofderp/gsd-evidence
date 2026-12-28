import Mathlib.FieldTheory.Finite.Basic

namespace UCFH.Fibers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Fiber (f : V →ₗ[K] K) (a : K) := {x : V // f x = a}

def fiberTranslate (f : V →ₗ[K] K) (a b : K) (v : V)
    (hv : f v = b - a) : Fiber f a ≃ Fiber f b where
  toFun x := ⟨x.1 + v, by
    rw [map_add, x.2, hv, add_comm a, sub_add_cancel]⟩
  invFun y := ⟨y.1 - v, by
    rw [map_sub, y.2, hv, sub_sub_cancel]⟩
  left_inv x := by
    apply Subtype.ext
    change x.1 + v - v = x.1
    simp
  right_inv y := by
    apply Subtype.ext
    change y.1 - v + v = y.1
    exact sub_add_cancel _ _

theorem equal_fiber_card (f : V →ₗ[K] K) (a b : K) (v : V)
    (hv : f v = b - a) [Fintype (Fiber f a)] [Fintype (Fiber f b)] :
    Fintype.card (Fiber f a) = Fintype.card (Fiber f b) :=
  Fintype.card_congr (fiberTranslate f a b v hv)

theorem equal_fiber_card_of_hit_one (f : V →ₗ[K] K) (a b : K) (v : V)
    (hv : f v = 1) [Fintype (Fiber f a)] [Fintype (Fiber f b)] :
    Fintype.card (Fiber f a) = Fintype.card (Fiber f b) := by
  apply equal_fiber_card f a b ((b-a) • v)
  rw [map_smul, hv, smul_eq_mul, mul_one]

theorem equal_fiber_card_of_nonzero_value (f : V →ₗ[K] K) (a b : K) (v : V)
    (hv : f v ≠ 0) [Fintype (Fiber f a)] [Fintype (Fiber f b)] :
    Fintype.card (Fiber f a) = Fintype.card (Fiber f b) := by
  apply equal_fiber_card_of_hit_one f a b ((f v)⁻¹ • v)
  rw [map_smul, smul_eq_mul]
  simp [hv]

theorem binary_fiber_balance {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (f : W →ₗ[ZMod 2] ZMod 2) (v : W) (hv : f v = 1)
    [Fintype (Fiber f 0)] [Fintype (Fiber f 1)] :
    Fintype.card (Fiber f 0) = Fintype.card (Fiber f 1) :=
  equal_fiber_card_of_hit_one f 0 1 v hv

#print axioms fiberTranslate
#print axioms equal_fiber_card
#print axioms equal_fiber_card_of_hit_one
#print axioms equal_fiber_card_of_nonzero_value
#print axioms binary_fiber_balance

end UCFH.Fibers
