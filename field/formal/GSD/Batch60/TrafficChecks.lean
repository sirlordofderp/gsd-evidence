import Mathlib.Tactic
namespace Review.Traffic
noncomputable section
open FiniteDimensional

theorem null_direction {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [Module.Finite ℝ Y] (f : X →ₗ[ℝ] Y)
    (h : finrank ℝ Y < finrank ℝ X) : ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! no
  have hin : Function.Injective f := by
    intro a b hab
    by_contra e
    exact no (a-b) (sub_ne_zero.mpr e) (by rw [map_sub,hab,sub_self])
  exact (not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hin)) h

theorem edge_rates (t j p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h : |j| < t) :
    let f := (t+j)/(2*p)
    let g := (t-j)/(2*q)
    0 < f ∧ 0 < g ∧ p*f+q*g=t ∧ p*f-q*g=j := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  dsimp only
  refine ⟨div_pos (by linarith) (by positivity),div_pos (by linarith) (by positivity),?_,?_⟩ <;>
    field_simp <;> ring

def prodRatio (a b c h : ℚ) := (a+h)*(b+h)*(c+h)/((a-h)*(b-h)*(c-h))
def pairSum (a b c : ℚ) := a*b+b*c+c*a

theorem entropy_pair :
    3+3+4 = (11/3+11/3+8/3 : ℚ) ∧
    pairSum 3 3 4 = pairSum (11/3) (11/3) (8/3) ∧
    prodRatio 3 3 4 (1/2) = 63/25 ∧
    prodRatio (11/3) (11/3) (8/3) (1/2) = 625/247 ∧ (63/25:ℚ) ≠ 625/247 := by
  norm_num [pairSum,prodRatio]

theorem root_rates (a b h : ℝ) :
    ((a+h)+h) + ((a-h)-h) = 2*a ∧ (a+h)-h = a ∧ (a-h)+h = a ∧
    (a+h)*b+b*(a-h)+(a-h)*(a+h)+h^2 = a^2+2*a*b := by
  constructor
  · ring
  refine ⟨by ring,by ring,by ring⟩

theorem sensitivity (R : ℝ) (h : 1 < R) :
    let k := (R-1)/(R+1)
    2*k/(1-k^2) = (R^2-1)/(2*R) ∧ 2*k^2/(1-k^2) = (R-1)^2/(2*R) := by
  have _hr : 0 < R := by linarith
  have hd : 0 < (R+1)^2-(R-1)^2 := by nlinarith
  dsimp only
  constructor <;> field_simp [hd.ne'] <;> ring

theorem upper_pair (Z e : ℝ) (h : 0 ≤ Z) (he : 0 ≤ e) :
    0 ≤ max 0 (Z-2*e) ∧ max 0 (Z-2*e) ≤ Z ∧ |Z-max 0 (Z-2*e)| ≤ 2*e := by
  have a := max_le h (by linarith : Z-2*e ≤ Z)
  have b := le_max_right (0:ℝ) (Z-2*e)
  exact ⟨le_max_left _ _,a,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem both_orders (L U : ℝ → ℝ) (l : Monotone L) (u : Monotone U)
    (x y Z e a b : ℝ) (xy : x ≤ y) (yz : y ≤ Z) (gap : y-x ≤ 2*e)
    (ha : L x ≤ a ∧ a ≤ U x) (hb : L y ≤ b ∧ b ≤ U y) :
    |a-b| ≤ U (min Z (x+2*e)) - L x := by
  have k := u (le_min yz (by linarith : y ≤ x+2*e))
  have j := l xy
  have i := u xy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem face (a b : ℝ) :
    min a b - max 0 (a+b-1) = min (min a b) (min (1-a) (1-b)) := by
  rcases le_total a b with p|p <;> rcases le_total 0 (a+b-1) with q|q <;>
    simp only [min_def,max_def] <;> split_ifs <;> linarith

theorem uniform_pair (c w e x y : ℝ) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    let d := min (2*w) e
    c ≤ c+2*d ∧ c+2*d ≤ c+4*w ∧ |(c+2*d)*x*y - c*x*y| ≤ 2*e := by
  let d := min (2*w) e
  have hp : 0 ≤ d := le_min (by positivity) he
  have hk : d ≤ e := min_le_right _ _
  have hu : d ≤ 2*w := min_le_left _ _
  change c ≤ c+2*d ∧ c+2*d ≤ c+4*w ∧ _
  refine ⟨by linarith,by linarith,?_⟩
  rw [show (c+2*d)*x*y - c*x*y = 2*d*(x*y) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*d),abs_mul]
  have k : |x| * |y| ≤ 1 := by simpa using mul_le_mul hx hy (abs_nonneg y) (by norm_num)
  nlinarith

#print axioms null_direction
#print axioms edge_rates
#print axioms entropy_pair
#print axioms root_rates
#print axioms sensitivity
#print axioms upper_pair
#print axioms both_orders
#print axioms face
#print axioms uniform_pair
end
end Review.Traffic
