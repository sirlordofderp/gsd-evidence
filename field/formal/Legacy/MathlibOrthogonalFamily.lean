import MathlibGramStep

open scoped BigOperators
open Module FiniteDimensional

namespace UCFH.Wave49

open UCFH.Wave48

universe u v
variable {X : Type u} [Fintype X]

theorem euclidean_square_positive (x : X → ℚ) (hx : x ≠ 0) :
    0 < euclideanDot x x := by
  classical
  have hex : ∃ k, x k ≠ 0 := by
    by_contra! h
    apply hx
    funext k
    exact h k
  obtain ⟨k, hk⟩ := hex
  unfold euclideanDot UCFH.Wave40.dot
  simp only [one_mul, ← pow_two]
  apply Finset.sum_pos'
  · intro j _
    exact sq_nonneg _
  · exact ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩

def dotMap (x : X → ℚ) : (X → ℚ) →ₗ[ℚ] ℚ where
  toFun := euclideanDot x
  map_add' := by
    intro a b
    simp only [euclideanDot, UCFH.Wave40.dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    simp only [euclideanDot, UCFH.Wave40.dot, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem rational_functional_kernel_dim {V : Type v} [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] (f : V →ₗ[ℚ] ℚ) (u : V) (hu : f u ≠ 0) :
    finrank ℚ ↥(LinearMap.ker f) + 1 = finrank ℚ V := by
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨(y / f u) • u, ?_⟩
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ y hu
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj] at h
  simp at h
  simpa [Nat.add_comm] using h

theorem orthogonal_family_of_dim (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    ∀ (emb : V →ₗ[ℚ] (X → ℚ)), Function.Injective emb → finrank ℚ V = n →
    ∃ c : Fin n → V,
      (∀ i, 0 < euclideanDot (emb (c i)) (emb (c i))) ∧
      (∀ i j, i ≠ j → euclideanDot (emb (c i)) (emb (c j)) = 0) := by
  induction n with
  | zero =>
    intro V _ _ _ emb _ _
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n ih =>
    intro V _ _ _ emb he hd
    haveI : Nontrivial V := finrank_pos_iff.mp (by rw [hd]; exact Nat.succ_pos _)
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    have heu : emb u ≠ 0 := by
      intro hz
      apply hu
      apply he
      simpa only [map_zero] using hz
    have hupos := euclidean_square_positive (emb u) heu
    let f : V →ₗ[ℚ] ℚ := (dotMap (emb u)).comp emb
    have hf : f u ≠ 0 := ne_of_gt hupos
    have hker : finrank ℚ ↥(LinearMap.ker f) = n := by
      have hh := rational_functional_kernel_dim f u hf
      omega
    let ek : ↥(LinearMap.ker f) →ₗ[ℚ] (X → ℚ) := emb.comp (LinearMap.ker f).subtype
    have heker : Function.Injective ek :=
      he.comp (fun _ _ h => Subtype.ext h)
    obtain ⟨w, hwn, hwo⟩ := ih ↥(LinearMap.ker f) ek heker hker
    let c : Fin (n + 1) → V := Fin.cases u (fun j => (w j).1)
    have cross (j : Fin n) : euclideanDot (emb u) (emb (w j).1) = 0 :=
      LinearMap.mem_ker.mp (w j).2
    refine ⟨c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [c] using hupos
      · simpa [c, ek, LinearMap.comp_apply] using hwn j
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        exact (h rfl).elim
      · intro _
        simpa [c] using cross b
      · intro _
        have hrev : euclideanDot (emb (w a).1) (emb u) = 0 :=
          (UCFH.Wave40.dot_symmetric (fun _ => 1) _ _).trans (cross a)
        simpa [c] using hrev
      · intro h
        have hab : a ≠ b := fun hh => h (congrArg Fin.succ hh)
        simpa [c, ek, LinearMap.comp_apply] using hwo a b hab

#print axioms euclidean_square_positive
#print axioms rational_functional_kernel_dim
#print axioms orthogonal_family_of_dim

end UCFH.Wave49
