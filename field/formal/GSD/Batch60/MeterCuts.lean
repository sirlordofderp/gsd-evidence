import Mathlib.Tactic
namespace Review.Meter
noncomputable section
def hit (l r t : ℝ) := l < t ∧ t ≤ r

theorem greedy (l r a b : ℝ) (endmin : r ≤ b) (miss : ¬ hit a b r) :
    ∀ t, hit l r t → ¬ hit a b t := by
  intro t h k
  exact miss ⟨lt_of_lt_of_le k.1 h.2,endmin⟩

theorem separate (x y e : ℝ) :
    (∃ t, x+e < t ∧ t ≤ y-e) ↔ 2*e < y-x := by
  constructor
  · rintro ⟨t,h,k⟩
    linarith
  · intro h
    exact ⟨y-e,by linarith,le_rfl⟩

theorem overlap (x y e : ℝ) (h : x ≤ y) (k : y-x ≤ 2*e) :
    ∃ z, |z-x| ≤ e ∧ |z-y| ≤ e := by
  exact ⟨(x+y)/2,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem translate (l r t z : ℝ) : hit (l+z) (r+z) (t+z) ↔ hit l r t := by
  simp [hit]

theorem enlarge (l r a x : ℝ) (h : l ≤ r) (ha : 0 ≤ a) :
    l-a ≤ x ∧ x ≤ r+a ↔ ∃ u, l ≤ u ∧ u ≤ r ∧ |x-u| ≤ a := by
  constructor
  · rintro ⟨p,q⟩
    refine ⟨max l (x-a), le_max_left _ _,max_le h (by linarith),abs_le.mpr ⟨?_,?_⟩⟩
    · have t : max l (x-a) ≤ x+a := max_le (by linarith) (by linarith)
      linarith
    · linarith [le_max_right l (x-a)]
  · rintro ⟨u,v,w,k⟩
    have z := abs_le.mp k
    constructor <;> linarith

theorem distinct (i j : ℕ) (e a b : ℝ) (he : 0 ≤ e)
    (x : hit (2*i-1+e) (2*i-e) a) (y : hit (2*j-1+e) (2*j-e) b) (h : i < j) :
    a < b := by
  have ij : (i : ℝ)+1 ≤ j := by exact_mod_cast h
  linarith [x.2,y.1]

theorem capacity {X : Type} [Fintype X] (k : ℕ) (trace : X → Fin k → Bool)
    (inj : Function.Injective trace) : Fintype.card X ≤ 2^k := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective trace inj

def worst (w e t : ℝ) := max (min w (t+e)) (min w (w-t+e))
theorem bisect (w e t : ℝ) :
    worst w e (w/2) = min w (w/2+e) ∧ worst w e (w/2) ≤ worst w e t := by
  have eq : worst w e (w/2) = min w (w/2+e) := by
    unfold worst
    rw [show w-w/2+e=w/2+e by ring,max_self]
  refine ⟨eq,?_⟩
  rw [eq]
  rcases le_total (w/2) t with h|h
  · exact le_max_of_le_left (min_le_min_left _ (by linarith))
  · exact le_max_of_le_right (min_le_min_left _ (by linarith))

def width (w e : ℝ) (n : ℕ) := 2*e + (w-2*e)/(2:ℝ)^n
theorem recurrence (w e : ℝ) (h : 2*e ≤ w) (n : ℕ) :
    worst (width w e n) e (width w e n/2) = width w e (n+1) := by
  rw [(bisect _ _ 0).1,min_eq_right]
  · unfold width
    rw [pow_succ]
    ring
  · unfold width
    linarith [div_nonneg (sub_nonneg.mpr h) (show (0:ℝ) ≤ 2^n by positivity)]

theorem slack (w e d : ℝ) :
    (∃ t, w+e < t ∧ t < d-e) ↔ w < d-2*e := by
  constructor
  · rintro ⟨t,h,k⟩
    linarith
  · intro h
    exact ⟨(w+d)/2,by linarith,by linarith⟩

#print axioms greedy
#print axioms separate
#print axioms overlap
#print axioms translate
#print axioms enlarge
#print axioms distinct
#print axioms capacity
#print axioms bisect
#print axioms recurrence
#print axioms slack
end
end Review.Meter
