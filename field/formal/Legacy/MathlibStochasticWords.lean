import Mathlib.LinearAlgebra.Dual
import Mathlib.LinearAlgebra.Quotient

namespace UCFH.StochasticWords

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Row := Module.Dual K V

def wordMap (A : I → V →ₗ[K] V) : List I → V →ₗ[K] V
  | [] => LinearMap.id
  | i :: w => (wordMap A w).comp (A i)

def wordRead (A : I → V →ₗ[K] V) (mass : Row (K := K) (V := V)) (w : List I) :
    Row (K := K) (V := V) := mass.comp (wordMap A w)

def rowSpan (A : I → V →ₗ[K] V) (mass : Row (K := K) (V := V)) :
    Subspace K (Row (K := K) (V := V)) :=
  Submodule.span K (Set.range (wordRead A mass))

def behaviorKer (A : I → V →ₗ[K] V) (mass : Row (K := K) (V := V)) : Subspace K V :=
  (rowSpan A mass).dualCoannihilator

def eqWords (A : I → V →ₗ[K] V) (mass : Row (K := K) (V := V)) (x y : V) : Prop :=
  ∀ w, wordRead A mass w x = wordRead A mass w y

def evaluateAt (v : V) : Row (K := K) (V := V) →ₗ[K] K where
  toFun := fun r => r v
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem ker_iff_words_zero (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) (v : V) :
    v ∈ behaviorKer A m ↔ ∀ w, wordRead A m w v = 0 := by
  unfold behaviorKer
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h w
    exact h (wordRead A m w) (Submodule.subset_span ⟨w, rfl⟩)
  · intro h
    have hle : rowSpan A m ≤ LinearMap.ker (evaluateAt (K := K) v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      exact LinearMap.mem_ker.mpr (h w)
    intro r hr
    exact LinearMap.mem_ker.mp (hle hr)

theorem eqWords_iff_difference (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) (x y : V) :
    eqWords A m x y ↔ x-y ∈ behaviorKer A m := by
  rw [ker_iff_words_zero]
  constructor
  · intro h w
    rw [map_sub, h w, sub_self]
  · intro h w
    exact sub_eq_zero.mp (by simpa only [map_sub] using h w)

theorem ker_invariant (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V))
    (i : I) (v : V) (h : v ∈ behaviorKer A m) : A i v ∈ behaviorKer A m := by
  rw [ker_iff_words_zero] at h ⊢
  intro w
  exact h (i :: w)

theorem eqWords_branch (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V))
    (i : I) {x y : V} (h : eqWords A m x y) :
    eqWords A m (A i x) (A i y) :=
  fun w => h (i :: w)

theorem eqWords_mass (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V))
    {x y : V} (h : eqWords A m x y) : m x = m y := h []

theorem eqWords_smul (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V))
    (c : K) {x y : V} (h : eqWords A m x y) : eqWords A m (c • x) (c • y) := by
  intro w
  rw [map_smul, map_smul, h w]

def posterior (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) (i : I) (x : V) : V :=
  (m (A i x))⁻¹ • A i x

theorem branch_mass_eq (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V))
    (i : I) {x y : V} (h : eqWords A m x y) : m (A i x) = m (A i y) :=
  eqWords_mass A m (eqWords_branch A m i h)

theorem posterior_congr (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V))
    (i : I) {x y : V} (h : eqWords A m x y) :
    eqWords A m (posterior A m i x) (posterior A m i y) := by
  unfold posterior
  rw [← branch_mass_eq A m i h]
  exact eqWords_smul A m _ (eqWords_branch A m i h)

theorem posterior_mass_one (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V))
    (i : I) (x : V) (hn : m (A i x) ≠ 0) : m (posterior A m i x) = 1 := by
  unfold posterior
  rw [map_smul]
  change (m (A i x))⁻¹ * m (A i x) = 1
  first | exact inv_mul_cancel₀ hn | exact inv_mul_cancel hn

def encode (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) :
    V →ₗ[K] (V ⧸ behaviorKer A m) :=
  (behaviorKer A m).mkQ

theorem encode_eq_iff (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) (x y : V) :
    encode A m x = encode A m y ↔ eqWords A m x y := by
  change (Submodule.Quotient.mk x : V ⧸ behaviorKer A m) = Submodule.Quotient.mk y ↔ _
  rw [Submodule.Quotient.eq, eqWords_iff_difference]

def qBranch (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) (i : I) :
    (V ⧸ behaviorKer A m) →ₗ[K] (V ⧸ behaviorKer A m) :=
  (behaviorKer A m).liftQ ((encode A m).comp (A i)) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change encode A m (A i x) = 0
    apply LinearMap.mem_ker.mp
    change A i x ∈ LinearMap.ker ((behaviorKer A m).mkQ)
    rw [Submodule.ker_mkQ]
    exact ker_invariant A m i x hx)

def qMass (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) :
    (V ⧸ behaviorKer A m) →ₗ[K] K :=
  (behaviorKer A m).liftQ m (by
    intro x hx
    exact LinearMap.mem_ker.mpr ((ker_iff_words_zero A m x).mp hx []))

theorem qBranch_encode (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) (i : I) (x : V) :
    qBranch A m i (encode A m x) = encode A m (A i x) := rfl

theorem qMass_encode (A : I → V →ₗ[K] V) (m : Row (K := K) (V := V)) (x : V) :
    qMass A m (encode A m x) = m x := rfl

#print axioms ker_iff_words_zero
#print axioms eqWords_iff_difference
#print axioms ker_invariant
#print axioms posterior_congr
#print axioms posterior_mass_one
#print axioms encode_eq_iff
#print axioms qBranch_encode
#print axioms qMass_encode

end UCFH.StochasticWords
