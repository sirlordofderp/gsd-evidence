import AtlasB37MarkedBayes
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional

/-! All effects act on the same supplied finite population. Test products
mean pointwise products before taking a weighted expectation. -/
namespace GSD42.FilteredEffects
open scoped BigOperators
open FiniteDimensional
variable {X : Type*}

abbrev Effect (X : Type*) := X → ℝ

def products (S : Set (Effect X)) (t : ℕ) : Set (Effect X) :=
  { f | ∃ w : List (Effect X), w.length ≤ t ∧ (∀ a ∈ w, a ∈ S) ∧ w.prod = f }

abbrev layer (S : Set (Effect X)) (t : ℕ) := Submodule.span ℝ (products S t)

private theorem mul_layer (S : Set (Effect X)) (t : ℕ) {a b : Effect X}
    (ha : a ∈ Submodule.span ℝ S) (hb : b ∈ layer S t) :
    a*b ∈ layer S (t+1) := by
  refine Submodule.span_induction (p := fun a => a*b ∈ layer S (t+1)) ha ?_ ?_ ?_ ?_
  · intro a' ha'
    refine Submodule.span_induction (p := fun b => a'*b ∈ layer S (t+1)) hb ?_ ?_ ?_ ?_
    · rintro _ ⟨w,len,h,rfl⟩
      exact Submodule.subset_span ⟨a'::w, by simp; omega,
        fun g hg => (List.mem_cons.mp hg).elim (fun e => e.symm ▸ ha') (h g), List.prod_cons⟩
    · simpa only [mul_zero] using (layer S (t+1)).zero_mem
    · intro u v hu hv
      simpa only [mul_add] using (layer S (t+1)).add_mem hu hv
    · intro c v hv
      have e : a' * (c • v) = c • (a' * v) := by
        funext x
        simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]
      rw [e]
      exact (layer S (t+1)).smul_mem c hv
  · simpa only [zero_mul] using (layer S (t+1)).zero_mem
  · intro u v hu hv
    simpa only [add_mul] using (layer S (t+1)).add_mem hu hv
  · intro c v hv
    have e : (c • v) * b = c • (v*b) := by
      funext x
      simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [e]
    exact (layer S (t+1)).smul_mem c hv

private theorem layer_le {S B : Set (Effect X)}
    (incl : Submodule.span ℝ S ≤ Submodule.span ℝ B) (t : ℕ) :
    layer S t ≤ layer B t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,len,rfl⟩
  induction w generalizing t with
  | nil => exact Submodule.subset_span ⟨[],by simp, by simp,rfl⟩
  | cons a w ih =>
    cases t with
    | zero => simp at hw
    | succ t =>
      rw [List.prod_cons]
      have sw : w.length ≤ t := by simp at hw; omega
      exact mul_layer B t (incl (Submodule.subset_span (len a (by simp))))
        (ih t sw (fun g hg => len g (List.mem_cons_of_mem _ hg)))

theorem same_first_span_same_products (S B : Set (Effect X))
    (same : Submodule.span ℝ S = Submodule.span ℝ B) (t : ℕ) :
    layer S t = layer B t :=
  le_antisymm (layer_le same.le t) (layer_le same.symm.le t)

theorem products_do_not_split (S : Set (Effect X)) (t : ℕ) {x y : X}
    (same : ∀ f ∈ S, f x = f y) : ∀ f ∈ layer S t, f x = f y := by
  intro f hf
  refine Submodule.span_induction (p := fun f => f x = f y) hf ?_ ?_ ?_ ?_
  · rintro _ ⟨w,hbound,hw,rfl⟩
    clear hbound
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.prod_cons]
      change a x * w.prod x = a y * w.prod y
      rw [same a (hw a (by simp)),ih (fun g hg => hw g (List.mem_cons_of_mem _ hg))]
  · rfl
  · intro f g hf hg
    simp only [Pi.add_apply,hf,hg]
  · intro c f hf
    simp only [Pi.smul_apply,hf]

variable [Fintype X]

noncomputable def expectation (p : X → ℝ) : Effect X →ₗ[ℝ] ℝ where
  toFun f := ∑ x, p x * f x
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem full_rank_iff (S : Set (Effect X)) :
    finrank ℝ (Submodule.span ℝ S) = Fintype.card X ↔ Submodule.span ℝ S = ⊤ := by
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    exact h.trans (finrank_pi ℝ).symm
  · intro h
    rw [h,finrank_top,finrank_pi]

theorem full_rank_identifies (S : Set (Effect X)) (full : Submodule.span ℝ S = ⊤)
    (p q : X → ℝ) (same : ∀ f ∈ S, expectation p f = expectation q f) : p = q := by
  classical
  let l := expectation p - expectation q
  have vanishes : Submodule.span ℝ S ≤ LinearMap.ker l :=
    Submodule.span_le.mpr fun f hf => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (same f hf))
  funext i
  let probe : Effect X := fun j => if j=i then 1 else 0
  have atProbe := LinearMap.mem_ker.mp (vanishes (show probe ∈ Submodule.span ℝ S by rw [full]; trivial))
  change (∑ j, p j * probe j) - (∑ j, q j * probe j) = 0 at atProbe
  simp only [probe,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at atProbe
  exact sub_eq_zero.mp atProbe

theorem deficient_fixed_total (S : Set (Effect X)) (incl : (1 : Effect X) ∈ S)
    (deficient : Submodule.span ℝ S ≠ ⊤) :
    ∃ d : X → ℝ, d ≠ 0 ∧ (∑ x, d x) = 0 ∧ ∀ f ∈ S, expectation d f = 0 := by
  classical
  obtain ⟨l,hn,lker⟩ := (Submodule.span ℝ S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr deficient)
  let d : X → ℝ := fun i => l (fun j => if i=j then 1 else 0)
  have rep (f : Effect X) : l f = expectation d f := by
    rw [l.pi_apply_eq_sum_univ f]
    simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,d]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have nd : d ≠ 0 := by
    intro z
    apply hn
    ext f
    simp [rep,z,expectation]
  have vanish (f : Effect X) (hf : f ∈ S) : expectation d f = 0 :=
    (rep f).symm.trans (LinearMap.mem_ker.mp (lker (Submodule.subset_span hf)))
  exact ⟨d,nd,by simpa [expectation] using vanish 1 incl,vanish⟩

theorem deficient_positive_alternative (S : Set (Effect X)) (incl : (1 : Effect X) ∈ S)
    (deficient : Submodule.span ℝ S ≠ ⊤) (p : X → ℝ) (positive : ∀ x, 0 < p x)
    (total : ∑ x, p x = 1) :
    ∃ q : X → ℝ, (∀ x, 0 < q x) ∧ (∑ x, q x = 1) ∧ q ≠ p ∧
      ∀ f ∈ S, expectation q f = expectation p f := by
  obtain ⟨d,nd,dt,hzero⟩ := deficient_fixed_total S incl deficient
  let R : X → S → ℝ := fun x f => f.val x
  let μ : S → ℝ := fun f => expectation p f.val
  have hp : GSD37.MarkedBayes.Admissible μ R p := ⟨positive,total,fun _ => rfl⟩
  have hd : GSD37.MarkedBayes.Direction R d := ⟨dt,fun f => hzero f.val f.property⟩
  obtain ⟨ε,hε,hnear⟩ := GSD37.MarkedBayes.positive_null_neighborhood hp hd nd
  have hpos : 0 < ε/2 := by linarith
  have ht : |ε/2| < ε := by rw [abs_of_pos hpos]; linarith
  obtain ⟨hq,neq⟩ := hnear (ε/2) ht
  exact ⟨_,hq.1,hq.2.1,neq hpos.ne',fun f hf => hq.2.2 ⟨f,hf⟩⟩

def signEffect (b : Bool) : ℝ := if b then 1 else -1

theorem same_sample_not_independent :
    expectation (fun _ : Bool => 1/2) (signEffect * signEffect) = 1 ∧
    expectation (fun _ : Bool × Bool => 1/4)
        (fun b => signEffect b.1 * signEffect b.2) =
      expectation (fun _ : Bool => 1/2) signEffect *
        expectation (fun _ : Bool => 1/2) signEffect ∧
    expectation (fun _ : Bool => 1/2) signEffect *
        expectation (fun _ : Bool => 1/2) signEffect = 0 := by
  norm_num [expectation, signEffect, Fintype.sum_prod_type, Fintype.sum_bool, Pi.mul_apply]

end GSD42.FilteredEffects
