import Mathlib.GroupTheory.GroupAction.Basic

namespace GSD13.AnonymousHistories
variable {G X : Type*} [Group G] [MulAction G X]

theorem endpoint_test (u v : G) (x : X) :
    u • x = v • x ↔ (v⁻¹ * u) • x = x := by
  constructor
  · intro h
    rw [mul_smul, h, inv_smul_smul]
  · intro h
    have hh := congrArg (fun z : X => v • z) h
    simpa [mul_smul] using hh

theorem complete_record (x y : X) :
    (∀ u v : G, (u • x = v • x ↔ u • y = v • y)) ↔
    (∀ w : G, (w • x = x ↔ w • y = y)) := by
  constructor
  · intro h w
    simpa using h w 1
  · intro h u v
    exact (endpoint_test u v x).trans ((h _).trans (endpoint_test u v y).symm)

theorem invisible_free_roles (xf yf : X)
    (free : ∀ (g : G) (z : X), g • z = z → g = 1) :
    ∀ u v : G, (u • xf = v • xf ↔ u • yf = v • yf) := by
  apply (complete_record xf yf).2
  intro w
  constructor <;> intro h
  · rw [free w xf h, one_smul]
  · rw [free w yf h, one_smul]

end GSD13.AnonymousHistories
