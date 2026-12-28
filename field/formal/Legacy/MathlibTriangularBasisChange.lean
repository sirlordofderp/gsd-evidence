import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.TriangularBasisChange

variable {K I M : Type*} [Field K] [AddCommGroup M] [Module K M]

def layer (weight : I → Nat) (b : I → M) (d : Nat) : Submodule K M :=
  Submodule.span K {x | ∃ i, weight i ≤ d ∧ x = b i}

def belowLayer (weight : I → Nat) (b : I → M) (d : Nat) : Submodule K M :=
  Submodule.span K {x | ∃ i, weight i < d ∧ x = b i}

theorem layer_generator (weight : I → Nat) (b : I → M) (d : Nat) (i : I)
    (hi : weight i ≤ d) : b i ∈ layer (K := K) weight b d :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem belowLayer_le (weight : I → Nat) (b : I → M) {e d : Nat} (h : e ≤ d) :
    belowLayer (K := K) weight b e ≤ layer (K := K) weight b d := by
  apply Submodule.span_le.mpr
  rintro x ⟨i, hi, rfl⟩
  exact layer_generator (K := K) weight b d i ((Nat.le_of_lt hi).trans h)

theorem equal_layers_of_triangular
    (weight : I → Nat) (m b : I → M) (c : I → K)
    (hc : ∀ i, c i ≠ 0)
    (htri : ∀ i, b i - c i • m i ∈ belowLayer (K := K) weight m (weight i)) (d : Nat) :
    layer (K := K) weight b d = layer (K := K) weight m d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    have hl := belowLayer_le (K := K) weight m hi (htri i)
    have hm := layer_generator (K := K) weight m d i hi
    have hmem := (layer (K := K) weight m d).add_mem hl ((layer (K := K) weight m d).smul_mem (c i) hm)
    rwa [sub_add_cancel] at hmem
  · have hind : ∀ k : Nat, ∀ i, weight i = k → weight i ≤ d → m i ∈ layer (K := K) weight b d := by
      intro k
      refine Nat.strong_induction_on k ?_
      intro e ih i he hi
      have hlow : belowLayer (K := K) weight m (weight i) ≤ layer (K := K) weight b d := by
        apply Submodule.span_le.mpr
        rintro x ⟨j, hj, rfl⟩
        have hj' : weight j < e := by simpa only [he] using hj
        exact ih (weight j) hj' j rfl (((Nat.le_of_lt hj).trans hi))
      have hrem := hlow (htri i)
      have hbi := layer_generator (K := K) weight b d i hi
      have hcm : c i • m i ∈ layer (K := K) weight b d := by
        have hmem := (layer (K := K) weight b d).sub_mem hbi hrem
        simpa only [sub_sub_cancel] using hmem
      have hmi := (layer (K := K) weight b d).smul_mem (c i)⁻¹ hcm
      have hinv : (c i)⁻¹ * c i = 1 := by
        first | exact inv_mul_cancel₀ (hc i) | exact inv_mul_cancel (hc i)
      rwa [smul_smul, hinv, one_smul] at hmi
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    exact hind (weight i) i rfl hi

#print axioms layer_generator
#print axioms belowLayer_le
#print axioms equal_layers_of_triangular

end UCFH.TriangularBasisChange
