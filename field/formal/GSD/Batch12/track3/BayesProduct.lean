import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace GSD.B12.Development.Bayes

variable {X Y : Type*}
def Separable (m : X → Y → ℚ) := ∃ u : X → ℚ, ∃ v : Y → ℚ, ∀ i j, m i j = u i * v j

theorem updated_separable_iff (p : X → ℚ) (q : Y → ℚ) (L : X → Y → ℚ) (z : ℚ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ j, q j ≠ 0) (hz : z ≠ 0) :
    Separable (fun i j => p i * q j * L i j / z) ↔ Separable L := by
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨fun i => z * u i / p i, fun j => v j / q j, ?_⟩
    intro i j
    have he := h i j
    field_simp [hz] at he
    field_simp [hp i, hq j]
    linear_combination he
  · rintro ⟨u,v,h⟩
    refine ⟨fun i => p i * u i / z, fun j => q j * v j, ?_⟩
    intro i j
    change p i * q j * L i j / z = (p i * u i / z) * (q j * v j)
    rw [h i j]
    ring

theorem separable_minor (m : X → Y → ℚ) (h : Separable m) (i k : X) (j l : Y) :
    m i j * m k l = m i l * m k j := by
  obtain ⟨u,v,h⟩ := h
  simp only [h]
  ring

theorem minors_suffice_at_nonzero_pivot (m : X → Y → ℚ) (r : X) (c : Y)
    (hp : m r c ≠ 0) (h : ∀ i j, m i j * m r c = m i c * m r j) : Separable m := by
  refine ⟨fun i => m i c, fun j => m r j / m r c, ?_⟩
  intro i j
  field_simp [hp]
  exact h i j

end GSD.B12.Development.Bayes
