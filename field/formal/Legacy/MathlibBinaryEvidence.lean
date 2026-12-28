import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.ZMod.Basic

namespace UCFH.BinaryEvidence

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

abbrev Row := V →ₗ[ZMod 2] ZMod 2

def invisible (S : Set (Row (V := V))) (v : V) : Prop :=
  ∀ r ∈ S, r v = 0

def observes (S : Set (Row (V := V))) (x : V) : ↥S → ZMod 2 :=
  fun r => r.val x

theorem invisible_iff_observes_equal (S : Set (Row (V := V))) (x y : V) :
    invisible S (y - x) ↔ observes S y = observes S x := by
  constructor
  · intro h
    funext r
    change r.val y = r.val x
    exact sub_eq_zero.mp (by simpa only [map_sub] using h r.val r.property)
  · intro h r hr
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun h ⟨r,hr⟩)

theorem nonzero_is_one (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  have hv : a.val < 2 := ZMod.val_lt a
  have hcast : (a.val : ZMod 2) = a := ZMod.natCast_zmod_val a
  have hn : a.val ≠ 0 := by
    intro hz
    rw [hz] at hcast
    exact ha (by simpa using hcast.symm)
  have ho : a.val = 1 := by omega
  rw [ho] at hcast
  simpa using hcast.symm

theorem witness_from_nonimplication (S : Set (Row (V := V))) (g : Row (V := V))
    (h : ¬ ∀ v, invisible S v → g v = 0) :
    ∃ v, invisible S v ∧ g v = 1 := by
  classical
  by_contra hn
  apply h
  intro v hv
  by_contra hg
  exact hn ⟨v, hv, nonzero_is_one (g v) hg⟩

theorem shifted_collision (S : Set (Row (V := V))) (g : Row (V := V))
    (v : V) (hS : invisible S v) (hg : g v = 1) (x : V) :
    observes S (x + v) = observes S x ∧ g (x + v) = g x + 1 ∧
      g (x + v) ≠ g x := by
  have he : g (x + v) = g x + 1 := by rw [map_add, hg]
  refine ⟨?_, he, ?_⟩
  · funext r
    change r.val (x + v) = r.val x
    rw [map_add, hS r.val r.property, add_zero]
  · intro hh
    have hz : g x + 1 = g x + 0 := by simpa only [add_zero] using he.symm.trans hh
    have hc : (1 : ZMod 2) = 0 := add_left_cancel hz
    exact one_ne_zero hc

theorem no_exact_decoder_of_witness (S : Set (Row (V := V))) (g : Row (V := V))
    (v : V) (hS : invisible S v) (hg : g v = 1) :
    ¬ ∃ decode : (↥S → ZMod 2) → ZMod 2, ∀ x, decode (observes S x) = g x := by
  rintro ⟨decode, h⟩
  have hc := shifted_collision S g v hS hg 0
  exact hc.2.2 (by rw [← h (0 + v), hc.1, h])

noncomputable def decoder (S : Set (Row (V := V))) (g : Row (V := V))
    (o : ↥S → ZMod 2) : ZMod 2 := by
  classical
  exact if h : ∃ x, observes S x = o then g (Classical.choose h) else 0

theorem decoder_exact_of_kernel (S : Set (Row (V := V))) (g : Row (V := V))
    (h : ∀ v, invisible S v → g v = 0) (x : V) :
    decoder S g (observes S x) = g x := by
  classical
  unfold decoder
  have he : ∃ y, observes S y = observes S x := ⟨x, rfl⟩
  rw [dif_pos he]
  have hv := h (Classical.choose he - x)
    ((invisible_iff_observes_equal S x _).mpr (Classical.choose_spec he))
  exact sub_eq_zero.mp (by simpa only [map_sub] using hv)

#print axioms invisible_iff_observes_equal
#print axioms witness_from_nonimplication
#print axioms shifted_collision
#print axioms no_exact_decoder_of_witness
#print axioms decoder_exact_of_kernel

end UCFH.BinaryEvidence
