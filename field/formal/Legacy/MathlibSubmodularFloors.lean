import MathlibSpanReadout
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Data.Finset.Image

namespace UCFH.SubmodularFloors

open FiniteDimensional

variable {K M A : Type*} [Field K] [AddCommGroup M] [Module K M]

def pullWord (act : A → M →ₗ[K] M) : List A → M → M
  | [], x => x
  | a :: w, x => act a (pullWord act w x)

def orbitSet (act : A → M →ₗ[K] M) (S : Set M) : Set M :=
  {y | ∃ x ∈ S, ∃ w, pullWord act w x = y}

def closure (act : A → M →ₗ[K] M) (S : Set M) : Submodule K M :=
  Submodule.span K (orbitSet act S)

theorem orbit_mono (act : A → M →ₗ[K] M) {S T : Set M} (h : S ⊆ T) :
    orbitSet act S ⊆ orbitSet act T := by
  rintro y ⟨x,hx,w,hw⟩
  exact ⟨x,h hx,w,hw⟩

theorem orbit_union (act : A → M →ₗ[K] M) (S T : Set M) :
    orbitSet act (S ∪ T) = orbitSet act S ∪ orbitSet act T := by
  ext y
  constructor
  · rintro ⟨x,hx,w,hw⟩
    rcases hx with hs | ht
    · exact Or.inl ⟨x,hs,w,hw⟩
    · exact Or.inr ⟨x,ht,w,hw⟩
  · rintro (⟨x,hx,w,hw⟩ | ⟨x,hx,w,hw⟩)
    · exact ⟨x,Or.inl hx,w,hw⟩
    · exact ⟨x,Or.inr hx,w,hw⟩

theorem submodular_closure [FiniteDimensional K M]
    (act : A → M →ₗ[K] M) (S T : Set M) :
    finrank K (closure act (S ∪ T)) + finrank K (closure act (S ∩ T)) ≤
      finrank K (closure act S) + finrank K (closure act T) := by
  have hl : closure act (S ∩ T) ≤ closure act S ⊓ closure act T := by
    apply le_inf
    · exact Submodule.span_mono (orbit_mono act (fun _ hx => hx.1))
    · exact Submodule.span_mono (orbit_mono act (fun _ hx => hx.2))
  have hu : closure act (S ∪ T) = closure act S ⊔ closure act T := by
    simp only [closure, orbit_union, Submodule.span_union]
  rw [hu, ← Submodule.finrank_sup_add_finrank_inf_eq (closure act S) (closure act T)]
  exact Nat.add_le_add_left (Submodule.finrank_mono hl) _

abbrev Raw := Fin 3 × Bool × Fin 3

def support : Finset Raw :=
  ((Finset.univ : Finset Raw).filter fun x => x.2.1 = false) ∪ {(0,true,0)}

def countAB := (support.image fun x => (x.1,x.2.1)).card
def countBC := (support.image fun x => (x.2.1,x.2.2)).card
def countB := (support.image fun x => x.2.1).card

theorem support_counts : countAB = 4 ∧ countBC = 4 ∧ countB = 2 ∧ support.card = 10 := by
  decide

theorem hartley_multiplicative_violation : countAB * countBC < countB * support.card := by
  decide

theorem exact_binary_widths :
    2^1 < countAB ∧ countAB ≤ 2^2 ∧
    2^1 < countBC ∧ countBC ≤ 2^2 ∧
    2^0 < countB ∧ countB ≤ 2^1 ∧
    2^3 < support.card ∧ support.card ≤ 2^4 := by
  decide

theorem ternary_bank_binary_widths :
    2^3 < (3:ℕ)^2 ∧ (3:ℕ)^2 ≤ 2^4 ∧
    2^4 < (3:ℕ)^3 ∧ (3:ℕ)^3 ≤ 2^5 ∧
    2^6 < (3:ℕ)^4 ∧ (3:ℕ)^4 ≤ 2^7 := by decide

#print axioms ternary_bank_binary_widths
#print axioms orbit_mono
#print axioms orbit_union
#print axioms submodular_closure
#print axioms support_counts
#print axioms hartley_multiplicative_violation
#print axioms exact_binary_widths

end UCFH.SubmodularFloors
