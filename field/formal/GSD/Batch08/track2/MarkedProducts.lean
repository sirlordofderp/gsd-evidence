import Mathlib.Algebra.Group.Basic

namespace GSD08.MarkedProducts
variable {V G : Type} [Group G] {E : V → V → Type}

inductive Walk (E : V → V → Type) : V → V → Type where
  | stop (p) : Walk E p p
  | step {p q r} (edge : E p q) (tail : Walk E q r) : Walk E p r

def grade (x : ∀ {p q}, E p q → G) : {p q : V} → Walk E p q → G
  | _, _, .stop _ => 1
  | _, _, .step e w => x e * grade x w

/-- A full access-product witness at each live vertex, with its calibrated suffix,
and one full access/edge/suffix witness per live edge force the relative gauges.
Order is significant. No commutation hypothesis. -/
theorem basis_forces (u u' v v' : V → G) (x y : ∀ {p q}, E p q → G)
    (base : ∀ q, u q * v q = u' q * v' q)
    (one : ∀ {p q} (e : E p q), u p * x e * v q = u' p * y e * v' q)
    {p q} (e : E p q) :
    x e * ((u q)⁻¹ * u' q) = ((u p)⁻¹ * u' p) * y e := by
  have hq := congrArg (fun z => (u q)⁻¹ * z) (base q)
  simp only [← mul_assoc, inv_mul_self, one_mul] at hq
  have he := congrArg (fun z => (u p)⁻¹ * z) (one e)
  simp only [← mul_assoc, inv_mul_self, one_mul] at he
  rw [hq, ← mul_assoc] at he
  exact mul_right_cancel he

theorem telescope (k : V → G) (x y : ∀ {p q}, E p q → G)
    (edge : ∀ {p q} (e : E p q), x e * k q = k p * y e)
    {p q} (w : Walk E p q) : grade x w * k q = k p * grade y w := by
  induction w with
  | stop => simp [grade]
  | step e w ih => rw [grade, grade, mul_assoc, ih, ← mul_assoc, edge, mul_assoc]

/-- Every marked full product is fixed once access products agree at the start
and at the specified terminal marks. -/
theorem basis_suffices (u u' v v' : V → G) (x y : ∀ {p q}, E p q → G)
    (base : ∀ q, u q * v q = u' q * v' q)
    (one : ∀ {p q} (e : E p q), u p * x e * v q = u' p * y e * v' q)
    {s m} (start : u s = u' s) (mark : v m = 1 ∧ v' m = 1)
    (w : Walk E s m) : grade x w = grade y w := by
  have hm := base m
  simp only [mark.1, mark.2, mul_one] at hm
  have t := telescope (fun q => (u q)⁻¹ * u' q) x y
    (fun e => basis_forces u u' v v' x y base one e) w
  simpa only [start,hm,inv_mul_self,one_mul,mul_one] using t
end GSD08.MarkedProducts
