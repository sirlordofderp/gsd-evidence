import Mathlib.Tactic
namespace Review.Band
noncomputable section
theorem secant (m M x : ℝ) (hm : 0 < m) (a : m ≤ x) (b : x ≤ M) :
    1/x ≤ (M+m-x)/(m*M) := by
  have hx := lt_of_lt_of_le hm a
  have hM := lt_of_lt_of_le hx b
  rw [div_le_div_iff hx (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem schur (m M x : ℝ) (hm : 0 < m) (a : m < x) (b : x < M) :
    (M/(x-m) + m/(M-x)) * (x-m*M/(M+m-x)) = M-m := by
  have l : 0 < x-m := by linarith
  have u : 0 < M-x := by linarith
  have w : 0 < M+m-x := by linarith
  field_simp
  ring

theorem whiten (m M x : ℝ) (hm : 0 < m) (hM : 0 < M) :
    x*((M+m-x)/(m*M)) ≤ (M+m)^2/(4*m*M) := by
  rw [← mul_div_assoc,div_le_div_iff (by positivity) (by positivity)]
  have a := mul_nonneg (sq_nonneg (2*x-M-m)) (show 0 ≤ m*M by positivity)
  linarith only [a]

theorem mix (m M d : ℝ) (hm : 0 < m) (h : m < M) (a : m ≤ d) (b : d ≤ M) :
    let p := (d-m)/(M-m)
    0 ≤ p ∧ p ≤ 1 ∧ p*M+(1-p)*m=d ∧ p/M+(1-p)/m=(M+m-d)/(m*M) := by
  have hd := sub_pos.mpr h
  have hM := hm.trans h
  dsimp only
  refine ⟨div_nonneg (sub_nonneg.mpr a) hd.le,(div_le_one hd).mpr (by linarith),?_,?_⟩ <;>
    field_simp <;> ring

theorem triangle_modes (m M : ℝ) (hm : 0 < m) (h : m ≤ M) :
    let a := (M-m/3)/2
    let b := m/3
    0 < a ∧ 0 < b ∧ 2*a+b=M ∧ 3*b=m := by
  dsimp only
  exact ⟨by linarith, by linarith, by ring, by ring⟩

theorem directed (r : ℝ) (h : 0 < r) :
    (3*r/2)/((3*r/2)^2+3*r^2/4)=1/(2*r) ∧ 1/(2*r) < 1/(3*r/2) := by
  constructor
  · field_simp
    ring
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem band_bridge (m M R S : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hr : 0 < R) (hs : 0 < S) :
    (1/R ≤ S ∧ S ≤ (m+M-R)/(m*M)) ↔
    (1/S ≤ R ∧ R ≤ (1/M+1/m-S)/((1/M)*(1/m))) := by
  rw [div_le_iff hr,div_le_iff hs,le_div_iff (by positivity : 0 < m*M),
      le_div_iff (by positivity : 0 < (1/M)*(1/m))]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨by rwa [mul_comm],by field_simp; rw [div_le_div_iff (by positivity) (by positivity)]; exact (mul_le_mul_iff_of_pos_right (by positivity : 0 < M*m)).mpr (by linarith)⟩
  · rintro ⟨p,q⟩
    exact ⟨by rwa [mul_comm],by field_simp at q; rw [div_le_div_iff (by positivity) (by positivity),mul_le_mul_iff_of_pos_right (by positivity : 0 < M*m)] at q; linarith⟩

theorem interp (l r y : ℝ) (a : l ≤ y) (b : y ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*r+(1-t)*l=y := by
  rcases (a.trans b).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  · have z := sub_pos.mpr h
    exact ⟨(y-l)/(r-l),div_nonneg (sub_nonneg.mpr a) z.le,
      (div_le_one z).mpr (by linarith),by field_simp; ring⟩

#print axioms secant
#print axioms schur
#print axioms whiten
#print axioms mix
#print axioms triangle_modes
#print axioms directed
#print axioms band_bridge
#print axioms interp
end
end Review.Band
