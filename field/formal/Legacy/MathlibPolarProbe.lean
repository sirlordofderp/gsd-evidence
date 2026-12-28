import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace UCFH.PolarProbe

open BigOperators
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Row := V →ₗ[K] K

def symmetric (B : V →ₗ[K] Row (K := K) (V := V)) : Prop :=
  ∀ x y, B x y = B y x

def observes (probe : I → V) (u : Row (K := K) (V := V)) : I → K :=
  fun i => u (probe i)

def evaluateAt (x : V) : Row (K := K) (V := V) →ₗ[K] K where
  toFun := fun u => u x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem range_zero_of_probe_zero
    (B : V →ₗ[K] Row (K := K) (V := V)) (hs : symmetric B)
    (probe : I → V)
    (hspan : Submodule.span K (Set.range (fun i => B (probe i))) = LinearMap.range B)
    (u : Row (K := K) (V := V)) (hu : u ∈ LinearMap.range B)
    (hz : ∀ i, u (probe i) = 0) : u = 0 := by
  rcases LinearMap.mem_range.mp hu with ⟨x, rfl⟩
  have hle : LinearMap.range B ≤ LinearMap.ker (evaluateAt (K := K) x) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change B (probe i) x = 0
    rw [hs (probe i) x, hz i]
  apply LinearMap.ext
  intro y
  have hh := LinearMap.mem_ker.mp (hle (LinearMap.mem_range.mpr ⟨y, rfl⟩))
  change B y x = 0 at hh
  change B x y = 0
  rw [hs x y, hh]

theorem probe_identifies_range
    (B : V →ₗ[K] Row (K := K) (V := V)) (hs : symmetric B)
    (probe : I → V)
    (hspan : Submodule.span K (Set.range (fun i => B (probe i))) = LinearMap.range B) :
    Function.Injective (fun u : LinearMap.range B => observes probe u.val) := by
  intro u v h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply range_zero_of_probe_zero B hs probe hspan _
    ((LinearMap.range B).sub_mem u.property v.property)
  intro i
  exact sub_eq_zero.mpr (congrFun h i)

theorem unique_image_from_probes
    (B : V →ₗ[K] Row (K := K) (V := V)) (hs : symmetric B)
    (probe : I → V)
    (hspan : Submodule.span K (Set.range (fun i => B (probe i))) = LinearMap.range B)
    (x : V) :
    ∃! u : LinearMap.range B, ∀ i, u.val (probe i) = B (probe i) x := by
  let u : LinearMap.range B := ⟨B x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩
  have hu (i : I) : u.val (probe i) = B (probe i) x := hs x (probe i)
  refine ⟨u, hu, ?_⟩
  intro v hv
  apply probe_identifies_range B hs probe hspan
  funext i
  exact (hv i).trans (hu i).symm

theorem symmetric_eq_of_same_spanning_probes
    (B C : V →ₗ[K] Row (K := K) (V := V)) (hB : symmetric B) (hC : symmetric C)
    (probe : I → V)
    (hspanB : Submodule.span K (Set.range (fun i => B (probe i))) = LinearMap.range B)
    (hspanC : Submodule.span K (Set.range (fun i => C (probe i))) = LinearMap.range C)
    (hsame : ∀ i, B (probe i) = C (probe i)) : B = C := by
  have he : (fun i => B (probe i)) = fun i => C (probe i) := funext hsame
  have hr : LinearMap.range B = LinearMap.range C := by rw [← hspanB, ← hspanC, he]
  apply LinearMap.ext
  intro x
  have hx : C x ∈ LinearMap.range B := by
    rw [hr]
    exact LinearMap.mem_range.mpr ⟨x,rfl⟩
  have heq := (unique_image_from_probes B hB probe hspanB x)
  rcases heq with ⟨u, _, hu⟩
  have h₁ := hu ⟨B x, LinearMap.mem_range.mpr ⟨x,rfl⟩⟩ (fun i => hB x (probe i))
  have h₂ := hu ⟨C x,hx⟩ (fun i => by rw [hC x (probe i), hsame i])
  exact congrArg Subtype.val (h₁.trans h₂.symm)

theorem probe_gram_bijective [Fintype I] [Fintype K]
    (B : V →ₗ[K] Row (K := K) (V := V)) (hs : symmetric B)
    (probe : I → V)
    (hspan : Submodule.span K (Set.range (fun i => B (probe i))) = LinearMap.range B)
    (hind : LinearIndependent K (fun i => B (probe i))) :
    Function.Bijective (fun a : I → K => observes probe (∑ i, a i • B (probe i))) := by
  classical
  let gram : (I → K) → (I → K) := fun a => observes probe (∑ i, a i • B (probe i))
  have hinj : Function.Injective gram := by
    intro a b he
    let col : (I → K) → LinearMap.range B := fun q =>
      ⟨∑ i, q i • B (probe i), (LinearMap.range B).sum_mem (fun i _ =>
        (LinearMap.range B).smul_mem _ (LinearMap.mem_range.mpr ⟨probe i, rfl⟩))⟩
    have hcol : col a = col b := probe_identifies_range B hs probe hspan he
    have hval : (∑ i, a i • B (probe i)) = ∑ i, b i • B (probe i) :=
      congrArg Subtype.val hcol
    have hzero : (∑ i, (a i - b i) • B (probe i)) = 0 := by
      calc
        _ = ∑ i : I, (a i • B (probe i) - b i • B (probe i)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact sub_smul (a i) (b i) (B (probe i))
        _ = _ := by rw [Finset.sum_sub_distrib, hval, sub_self]
    have hcoef := Fintype.linearIndependent_iff.mp hind (fun i => a i - b i) hzero
    funext i
    exact sub_eq_zero.mp (hcoef i)
  exact (Fintype.bijective_iff_injective_and_card gram).mpr ⟨hinj, rfl⟩

#print axioms range_zero_of_probe_zero
#print axioms probe_identifies_range
#print axioms unique_image_from_probes
#print axioms symmetric_eq_of_same_spanning_probes
#print axioms probe_gram_bijective

end UCFH.PolarProbe
