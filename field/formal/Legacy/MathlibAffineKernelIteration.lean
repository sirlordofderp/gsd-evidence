import MathlibAffineActionKernel
import Mathlib.LinearAlgebra.FiniteDimensional

namespace UCFH.AffineKernelIteration

open UCFH.AffineActionKernel UCFH.ZModPeriod

variable {p : Nat} [NeZero p]
variable {V I H : Type*} [AddCommGroup V] [Module (ZMod p) V]

def interior (A : I → V →ₗ[ZMod p] V) (U : Submodule (ZMod p) V) :
    Submodule (ZMod p) V where
  carrier := {v | v ∈ U ∧ ∀ i, A i v ∈ U}
  zero_mem' := ⟨U.zero_mem, fun i => by rw [map_zero]; exact U.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨U.add_mem hx hy, fun i => by rw [map_add]; exact U.add_mem (hx' i) (hy' i)⟩
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    exact ⟨U.smul_mem a hx, fun i => by rw [map_smul]; exact U.smul_mem a (hx' i)⟩

def iterateInterior (A : I → V →ₗ[ZMod p] V) (f : V → H) :
    Nat → Submodule (ZMod p) V
  | 0 => periodSubmodule (p := p) f
  | n+1 => interior A (iterateInterior A f n)

theorem iteration_descends (A : I → V →ₗ[ZMod p] V) (f : V → H) (n : Nat) :
    iterateInterior A f (n+1) ≤ iterateInterior A f n :=
  fun _ hv => hv.1

theorem kernel_le_iteration (A : I → V →ₗ[ZMod p] V) (f : V → H) (n : Nat) :
    invariantKernel A f ≤ iterateInterior A f n := by
  induction n with
  | zero => exact kernel_le_period A f
  | succ n ih =>
    intro v hv
    exact ⟨ih hv, fun i => ih (kernel_invariant A f i v hv)⟩

theorem iteration_le_period (A : I → V →ₗ[ZMod p] V) (f : V → H) (n : Nat) :
    iterateInterior A f n ≤ periodSubmodule (p := p) f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (iteration_descends A f n).trans ih

theorem iteration_eq_kernel_at_fixpoint (A : I → V →ₗ[ZMod p] V) (f : V → H) (n : Nat)
    (hfix : iterateInterior A f (n+1) = iterateInterior A f n) :
    iterateInterior A f n = invariantKernel A f := by
  apply le_antisymm _ (kernel_le_iteration A f n)
  apply kernel_largest A f _ (iteration_le_period A f n)
  intro i v hv
  have he : v ∈ iterateInterior A f (n+1) := by rwa [hfix]
  exact he.2 i

section Rank

variable [Fact (Nat.Prime p)] [FiniteDimensional (ZMod p) V]

theorem iteration_fixed_by_period_rank (A : I → V →ₗ[ZMod p] V) (f : V → H) :
    ∃ n ≤ FiniteDimensional.finrank (ZMod p) (periodSubmodule (p := p) f),
      iterateInterior A f (n+1) = iterateInterior A f n := by
  classical
  let r := FiniteDimensional.finrank (ZMod p) (periodSubmodule (p := p) f)
  by_contra hn
  have hs (i : Nat) (hi : i ≤ r) :
      iterateInterior A f (i+1) < iterateInterior A f i :=
    lt_of_le_of_ne (iteration_descends A f i) (fun he => hn ⟨i,hi,he⟩)
  have hd : ∀ i ≤ r+1, FiniteDimensional.finrank (ZMod p) (iterateInterior A f i) + i ≤ r := by
    intro i
    induction i with
    | zero => intro _; exact Nat.le_refl _
    | succ i ih =>
      intro hi
      have hb : i ≤ r := by omega
      have hlt := Submodule.finrank_lt_finrank_of_lt (hs i hb)
      have hind := ih (by omega)
      omega
  have he := hd (r+1) (Nat.le_refl _)
  omega

theorem reaches_exact_kernel (A : I → V →ₗ[ZMod p] V) (f : V → H) :
    ∃ n ≤ FiniteDimensional.finrank (ZMod p) (periodSubmodule (p := p) f),
      iterateInterior A f n = invariantKernel A f := by
  rcases iteration_fixed_by_period_rank A f with ⟨n,hn,hf⟩
  exact ⟨n, hn, iteration_eq_kernel_at_fixpoint A f n hf⟩

end Rank

#print axioms iteration_descends
#print axioms iteration_eq_kernel_at_fixpoint
#print axioms iteration_fixed_by_period_rank
#print axioms reaches_exact_kernel

end UCFH.AffineKernelIteration
