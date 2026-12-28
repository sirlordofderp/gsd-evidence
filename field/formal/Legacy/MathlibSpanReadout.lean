import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.ReadoutSpan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Row (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] K

def Agrees (S : Set (Row K V)) (x y : V) : Prop :=
  ∀ f ∈ S, f x = f y

def agreementSpace (x y : V) : Submodule K (Row K V) where
  carrier := {f | f x = f y}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a x = a y at ha
    change b x = b y at hb
    change a x + b x = a y + b y
    rw [ha, hb]
  smul_mem' := by
    intro c a ha
    change a x = a y at ha
    change c * a x = c * a y
    rw [ha]

theorem span_eval {S : Set (Row K V)} {x y : V} {g : Row K V}
    (h : Agrees S x y) (hg : g ∈ Submodule.span K S) :
    g x = g y := by
  have hS : S ⊆ (agreementSpace (K := K) x y : Set (Row K V)) := by
    intro f hf
    exact h f hf
  have hspan : Submodule.span K S ≤ agreementSpace (K := K) x y :=
    Submodule.span_le.mpr hS
  exact hspan hg

theorem agrees_span_iff (S : Set (Row K V)) (x y : V) :
    Agrees (Submodule.span K S : Set (Row K V)) x y ↔ Agrees S x y := by
  constructor
  · intro h f hf
    exact h f (Submodule.subset_span hf)
  · intro h f hf
    exact span_eval h hf

theorem compatible_bank {S T : Set (Row K V)}
    (hTS : T ⊆ (Submodule.span K S : Set (Row K V))) {x y : V} :
    Agrees S x y → Agrees T x y := by
  intro h f hf
  exact span_eval h (hTS hf)

theorem span_union_bank (S T : Set (Row K V)) :
    Submodule.span K (S ∪ T) = Submodule.span K S ⊔ Submodule.span K T := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro f hf
    rcases hf with hf | hf
    · exact Submodule.mem_sup.mpr
        ⟨f, Submodule.subset_span hf, 0, (Submodule.span K T).zero_mem, add_zero f⟩
    · exact Submodule.mem_sup.mpr
        ⟨0, (Submodule.span K S).zero_mem, f, Submodule.subset_span hf, zero_add f⟩
  · apply sup_le
    · apply Submodule.span_le.mpr
      intro f hf
      exact Submodule.subset_span (Or.inl hf)
    · apply Submodule.span_le.mpr
      intro f hf
      exact Submodule.subset_span (Or.inr hf)

theorem union_no_loss (S T : Set (Row K V)) (x y : V) :
    Agrees (S ∪ T) x y ↔ Agrees S x y ∧ Agrees T x y := by
  constructor
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩
  · rintro ⟨hs, ht⟩ f (hf | hf)
    · exact hs f hf
    · exact ht f hf

theorem compatible_union_equivalent {S T : Set (Row K V)}
    (hTS : T ⊆ (Submodule.span K S : Set (Row K V))) (x y : V) :
    Agrees (S ∪ T) x y ↔ Agrees S x y := by
  rw [union_no_loss]
  exact ⟨And.left, fun h => ⟨h, compatible_bank hTS h⟩⟩

theorem agrees_iff_difference_in_kernels (S : Set (Row K V)) (x y : V) :
    Agrees S x y ↔ ∀ f ∈ S, x - y ∈ LinearMap.ker f := by
  constructor
  · intro h f hf
    rw [LinearMap.mem_ker, map_sub, h f hf, sub_self]
  · intro h f hf
    have hz := LinearMap.mem_ker.mp (h f hf)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz

#print axioms span_eval
#print axioms agrees_span_iff
#print axioms compatible_bank
#print axioms span_union_bank
#print axioms union_no_loss
#print axioms compatible_union_equivalent
#print axioms agrees_iff_difference_in_kernels

end UCFH.ReadoutSpan
