import PolicyCells
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
namespace Review.Gate
open Review.Policy

def trit (a : Fin 3) (b : Bool) := 4 + a.val * 8 + (if b then 2 else 0) - 1
def read (n : ℕ) := (if n ≥ 8 then 1 else 0) + (if n ≥ 16 then 1 else 0)

theorem calibration : ∀ a b, read (trit a b) = a.val := by decide

theorem address {k : ℕ} {Q : Type} [Fintype Q] (e : (Fin k → Fin 3) → Q)
    (d : Q → Fin k → ℕ) (coin : (Fin k → Fin 3) → Fin k → Bool)
    (good : ∀ x j, d (e x) j = read (trit (x j) (coin x j))) :
    3^k ≤ Fintype.card Q := by
  have inj : Function.Injective e := by
    intro x y h
    funext j
    apply Fin.ext
    rw [← calibration (x j) (coin x j), ← calibration (y j) (coin y j), ← good, ← good,h]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective e inj

theorem cover {H Q : Type} (good : Set H → Prop)
    (down : ∀ a b, a ⊆ b → good b → good a) :
    (∃ c : Q → Set H, (∀ x, ∃ q, x ∈ c q) ∧ ∀ q, good (c q)) ↔
    (∃ e : H → Q, ∀ q, good {x | e x = q}) := by
  constructor
  · rintro ⟨c,h,k⟩
    choose e he using h
    refine ⟨e,fun q => down _ (c q) ?_ (k q)⟩
    intro x hx
    change e x = q at hx
    exact hx ▸ he x
  · rintro ⟨e,h⟩
    exact ⟨fun q => {x | e x = q},fun x => ⟨e x,rfl⟩,h⟩

theorem single_probe :
    (∀ x y : Fin 3, x ≠ y → ∃ a : Fin 3, decide (x=a) ≠ decide (y=a)) ∧
    (∀ a : Fin 3, ∃ x y : Fin 3, x ≠ y ∧ decide (x=a) = decide (y=a)) := by decide

theorem noncontiguous (f : Fin 3 → Fin 2) (a : f 0 ≠ f 1) (b : f 1 ≠ f 2) :
    f 0 = f 2 := by omega

def near (i j : Fin 5) : Prop := i = j ∨ i+1 = j ∨ j+1 = i
instance (i j : Fin 5) : Decidable (near i j) := by unfold near; infer_instance
theorem product_color : ∀ i j k l : Fin 5, near i k → near j l →
    i+2*j=k+2*l → i=k ∧ j=l := by decide

theorem exchange (p q x y t : ℝ) (h : p ≤ q) (ht : 0 ≤ t) :
    p*(x+t)+q*(y-t) ≤ p*x+q*y := by nlinarith

theorem front {I : Type} [Fintype I] (p x y : I → ℝ) (cut : ℝ)
    (mass : ∑ i, x i = ∑ i, y i)
    (below : ∀ i, p i < cut → y i ≤ x i)
    (above : ∀ i, cut < p i → x i ≤ y i) :
    ∑ i, p i * x i ≤ ∑ i, p i * y i := by
  have e : ∑ i, (p i - cut) * (y i - x i) ≥ 0 := by
    apply Finset.sum_nonneg
    intro i _
    rcases lt_trichotomy (p i) cut with h|h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr (below i h))
    · simp [h]
    · exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (above i h))
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,mass] at e
  linarith

theorem joint {I : Type} {W V : I → Type} (s : ∀ i, W i → Prop)
    (f g : ∀ i, W i → V i) :
    (∃ w : ∀ i, W i, (∀ i, s i (w i)) ∧ (fun i => f i (w i)) ≠ (fun i => g i (w i))) ↔
    (∀ i, ∃ u, s i u) ∧ ∃ i u, s i u ∧ f i u ≠ g i u := by
  classical
  constructor
  · rintro ⟨w,h,d⟩
    refine ⟨fun i => ⟨_,h i⟩,?_⟩
    by_contra a
    exact d (funext fun i => by
      exact Classical.byContradiction fun ne => a ⟨i,w i,h i,ne⟩)
  · rintro ⟨a,i,u,h,d⟩
    choose w hw using a
    refine ⟨Function.update w i u,?_,?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        simpa using h
      · simpa [eq] using hw j
    · intro e
      apply d
      simpa using congrFun e i

#print axioms joint
#print axioms calibration
#print axioms address
#print axioms cover
#print axioms single_probe
#print axioms noncontiguous
#print axioms product_color
#print axioms exchange
#print axioms front
end Review.Gate
