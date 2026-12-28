import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GSD.B22.CovarianceChartMigration

/-- Retain the first j axes; append n new axes. Pair (a,b) requests the
diagonal read when a=b and the polarization read otherwise. -/
def menu (j : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => menu j n ++ (List.range (j+n+1)).map (fun a => (a,j+n))

theorem menu_mem (j n a b : ℕ) :
    (a,b) ∈ menu j n ↔ j ≤ b ∧ b < j+n ∧ a ≤ b := by
  induction n with
  | zero => simp [menu]
            omega
  | succ n ih =>
    simp only [menu, List.mem_append, List.mem_map, List.mem_range,
      Prod.mk.injEq, ih]
    constructor
    · rintro (h | ⟨w, hw, rfl, rfl⟩) <;> omega
    · rintro ⟨h1,h2,h3⟩
      by_cases hb : b = j+n
      · exact Or.inr ⟨a, by omega, rfl, hb.symm⟩
      · exact Or.inl ⟨h1,by omega,h3⟩

theorem menu_nodup (j n : ℕ) : (menu j n).Nodup := by
  induction n with
  | zero => simp [menu]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨ih, List.Nodup.map (fun _ _ h => congrArg Prod.fst h) (List.nodup_range _), ?_⟩
    apply List.disjoint_left.mpr
    rintro ⟨a,b⟩ hab hmap
    obtain ⟨x,_,he⟩ := List.mem_map.mp hmap
    have he' : j+n=b := congrArg Prod.snd he
    have hh := (menu_mem j n a b).mp hab
    omega

theorem menu_size_twice (j n : ℕ) :
    2 * (menu j n).length + j*(j+1) = (j+n)*(j+n+1) := by
  induction n with
  | zero => simp [menu]
  | succ n ih =>
    simp only [menu, List.length_append, List.length_map, List.length_range]
    calc
      2 * ((menu j n).length + (j+n+1)) + j*(j+1) =
        (2 * (menu j n).length + j*(j+1)) + 2*(j+n+1) := by ring
      _ = _ := by rw [ih]; ring

theorem menu_size (j n : ℕ) :
    (menu j n).length = ((j+n)*(j+n+1))/2 - (j*(j+1))/2 := by
  have h := menu_size_twice j n
  omega

section Recover
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def probe (v : ℕ → V) (a b : ℕ) := if a = b then v b else v a + v b

noncomputable def recover (j : ℕ) (old reply : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  let diag := fun i => if i < j then old i i else reply i i
  if b < j then old a b else if a = b then diag b
    else (reply a b - diag a - diag b) / 2

theorem recover_entry (B : LinearMap.BilinForm ℝ V) (sym : ∀ x y, B x y = B y x)
    (j n : ℕ) (v : ℕ → V) (old reply : ℕ → ℕ → ℝ)
    (ho : ∀ a b, a ≤ b → b < j → old a b = B (v a) (v b))
    (hr : ∀ a b, (a,b) ∈ menu j n →
      reply a b = B (probe v a b) (probe v a b))
    (a b : ℕ) (hab : a ≤ b) (hb : b < j+n) :
    recover j old reply a b = B (v a) (v b) := by
  have diag : ∀ i, i < j+n → (if i < j then old i i else reply i i) = B (v i) (v i) := by
    intro i hi
    split
    · exact ho _ _ (le_refl _) ‹i < j›
    · simpa [probe] using hr i i ((menu_mem ..).mpr ⟨by omega,hi,le_refl _⟩)
  by_cases hj : b < j
  · simpa [recover,hj] using ho a b hab hj
  · by_cases he : a = b
    · subst a; simpa only [recover, if_neg hj, if_true] using diag b hb
    · have hm := hr a b ((menu_mem ..).mpr ⟨by omega,hb,hab⟩)
      simp only [recover,if_neg hj,if_neg he]
      have db : reply b b = B (v b) (v b) := by simpa [hj] using diag b hb
      rw [diag a (by omega),db,hm]
      simp only [probe,if_neg he,map_add,LinearMap.add_apply]
      rw [sym (v b) (v a)]
      ring

end Recover
end GSD.B22.CovarianceChartMigration
