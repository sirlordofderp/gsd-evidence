import Mathlib.Tactic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Four colors, a finite reset menu, exact outputs at times zero and one.
Each named letter is one permutation of the same alphabet. Separately, a
calibration law is allowed to place mass only on writable colors. -/
namespace GSD34.ResetCalibration
open scoped BigOperators

abbrev Color := Fin 4

structure Realizes (s : Finset Color) (L : Type) where
  encode : Color → L
  read : L → Color
  step : (a : s) → Equiv.Perm L
  now : ∀ x, read (encode x) = x
  next : ∀ (a : s) x, read (step a (encode x)) = a

def slots (s : Finset Color) (x : Color) := if x ∈ s then 4 else 1
abbrev Carrier (s : Finset Color) := Σ x : Color, Fin (slots s x)

private theorem embedding (s : Finset Color) {L : Type} (m : Realizes s L) :
    ∃ f : Carrier s → L, Function.Injective f := by
  have ei : Function.Injective m.encode := fun x y h => by
    simpa only [m.now] using congrArg m.read h
  let pack : Carrier s → L := fun ⟨x,j⟩ =>
    if hx : x ∈ s then m.step ⟨x,hx⟩ (m.encode (Fin.cast (if_pos hx) j))
    else m.encode x
  have colored (v : Carrier s) : m.read (pack v) = v.1 := by
    rcases v with ⟨x,j⟩
    by_cases hx : x ∈ s <;> simp [pack,hx,m.now,m.next]
  refine ⟨pack, ?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  have xy := (colored ⟨x,i⟩).symm.trans ((congrArg m.read e).trans (colored ⟨y,j⟩))
  change x = y at xy
  subst y
  congr 1
  by_cases hx : x ∈ s
  · have eq := ei ((m.step ⟨x,hx⟩).injective (by simpa [pack,hx] using e))
    exact Fin.ext (congrArg (fun v : Color => v.val) eq)
  · have hi := i.isLt
    have hj := j.isLt
    simp only [slots,if_neg hx] at hi hj
    apply Fin.ext
    omega

private theorem extend_assignment {L : Type} [Fintype L] (f g : Color → L)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ p : Equiv.Perm L, ∀ x, p (f x) = g x := by
  classical
  let h : L → L := fun y =>
    if hy : y ∈ Set.range f then g (Classical.choose hy) else y
  have him (x : Color) : h (f x) = g x := by
    have hfx : f x ∈ Set.range f := ⟨x,rfl⟩
    have sch : Classical.choose hfx = x := hf (Classical.choose_spec hfx)
    simp [h,hfx,sch]
  have maps : (Set.range f).MapsTo h (↑(Finset.univ : Finset L) : Set L) :=
    fun _ _ => Finset.mem_univ _
  have inj : (Set.range f).InjOn h := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ eq
    rw [him,him] at eq
    exact congrArg f (hg eq)
  obtain ⟨p,hp⟩ := maps.exists_equiv_extend_of_card_eq
    (t := Finset.univ) (by simp) inj
  let e : ↥(Finset.univ : Finset L) ≃ L := ⟨Subtype.val,fun x => ⟨x,Finset.mem_univ x⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨p.trans e, fun x => ?_⟩
  have e := hp (f x) ⟨x,rfl⟩
  exact e.trans (him x)

theorem carrier_count (s : Finset Color) : Fintype.card (Carrier s) = 4+3*s.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h : ∀ x, slots s x = 1 + (if x ∈ s then 3 else 0) := by
    intro x; by_cases hx : x ∈ s <;> simp [slots,hx]
  simp [h,Finset.sum_add_distrib,Finset.sum_ite_mem,Nat.mul_comm]

theorem dimension_lower (s : Finset Color) {L : Type} [Fintype L] (m : Realizes s L) :
    4+3*s.card ≤ Fintype.card L := by
  obtain ⟨f,hf⟩ := embedding s m
  rw [← carrier_count s]
  exact Fintype.card_le_of_injective f hf

theorem dimension_attain (s : Finset Color) : Nonempty (Realizes s (Carrier s)) := by
  classical
  let f : Color → Carrier s := fun x => ⟨x,⟨0,by by_cases hx : x ∈ s <;> simp [slots,hx]⟩⟩
  let g (a : s) : Color → Carrier s := fun i => ⟨a, Fin.cast (if_pos a.property).symm i⟩
  have fI : Function.Injective f := fun _ _ e => congrArg Sigma.fst e
  have gI (a : s) : Function.Injective (g a) := by
    intro x y h
    exact Fin.ext (congrArg (fun z : Carrier s => z.2.val) h)
  have hex (a : s) : ∃ p : Equiv.Perm (Carrier s), ∀ x, p (f x) = g a x :=
    extend_assignment f (g a) fI (gI a)
  refine ⟨⟨f,Sigma.fst,fun a => Classical.choose (hex a),fun _ => rfl,?_⟩⟩
  intro a x
  exact congrArg Sigma.fst (Classical.choose_spec (hex a) x)

def SupportedLaw (s : Finset Color) (p : Color → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ i ∉ s, p i = 0

/-- Total variation against the uniform law, written as total missing mass
from that law on coordinates where the calibrated weight is smaller. -/
noncomputable def tv (p : Color → ℝ) : ℝ := ∑ i, max (1/4-p i) 0
noncomputable def error (b : ℕ) : ℝ := 1 - (b:ℝ)/4

private theorem missing (s : Finset Color) :
    (∑ _i ∈ sᶜ, (1/4:ℝ)) = error s.card := by
  have h : s.card ≤ 4 := by simpa using s.card_le_univ
  simp [error,Finset.card_compl,Nat.cast_sub h]
  ring

theorem calibration_lower (s : Finset Color) (p : Color → ℝ) (hp : SupportedLaw s p) :
    error s.card ≤ tv p := by
  rw [←missing s,tv,←Finset.sum_add_sum_compl s]
  have z : (∑ i ∈ sᶜ, max (1/4-p i) 0) = ∑ _i ∈ sᶜ, (1/4:ℝ) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hp.2.2 x (Finset.mem_compl.mp hx),sub_zero,max_eq_left (by norm_num)]
  rw [z]
  have h : 0 ≤ ∑ i ∈ s, max (1/4-p i) 0 :=
    Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  linarith

noncomputable def uniformOn (s : Finset Color) (i : Color) : ℝ :=
  if i ∈ s then 1/(s.card:ℝ) else 0

theorem calibration_attain (s : Finset Color) (hs : s.Nonempty) :
    SupportedLaw s (uniformOn s) ∧ tv (uniformOn s) = error s.card := by
  have h : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h4 : (s.card:ℝ) ≤ 4 := by exact_mod_cast (show s.card ≤ 4 by simpa using s.card_le_univ)
  have lower : (1/4:ℝ) ≤ 1/(s.card:ℝ) := one_div_le_one_div_of_le h h4
  constructor
  · refine ⟨?_,?_,fun i hi => if_neg hi⟩
    · intro i; by_cases hi : i∈s <;> simp [uniformOn,hi,le_of_lt h]
    · simp [uniformOn,Finset.sum_ite_mem,h.ne']
  · rw [tv,←Finset.sum_add_sum_compl s,←missing s]
    have a : (∑ i ∈ s, max (1/4-uniformOn s i) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [uniformOn,if_pos hx,max_eq_right (sub_nonpos.mpr lower)]
    have b : (∑ i ∈ sᶜ, max (1/4-uniformOn s i) 0) = ∑ _i ∈ sᶜ, (1/4:ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [uniformOn,Finset.mem_compl.mp hx,max_eq_left (by norm_num : (0:ℝ) ≤ 1/4)]
    rw [a,b,zero_add]

theorem all_four_attain (b : ℕ) (hb : 0 < b) (hb4 : b ≤ 4) :
    ∃ s : Finset Color, s.card = b ∧ Nonempty (Realizes s (Carrier s)) ∧
      Fintype.card (Carrier s) = 4+3*b ∧
      SupportedLaw s (uniformOn s) ∧ tv (uniformOn s) = error b := by
  let s : Finset Color := Finset.univ.map (Fin.castLEEmb hb4)
  have h : s.card = b := by simp [s]
  have sn : s.Nonempty := Finset.card_pos.mp (h.symm ▸ hb)
  exact ⟨s,h,dimension_attain s,h ▸ carrier_count s,(calibration_attain s sn).1,
    h ▸ (calibration_attain s sn).2⟩

theorem ideal_pair_infeasible (s : Finset Color) {L : Type} [Fintype L]
    (r : Realizes s L) (p : Color → ℝ) (hp : SupportedLaw s p) :
    ¬ (Fintype.card L ≤ 7 ∧ tv p ≤ 0) := by
  rintro ⟨budget,zeroError⟩
  have h := (dimension_lower s r).trans budget
  have e := (calibration_lower s p hp).trans zeroError
  unfold error at e
  have low : 4 ≤ s.card := by
    exact_mod_cast (show (4:ℝ) ≤ s.card by linarith)
  omega

noncomputable def storage (b : ℕ) : ℝ := Real.logb 2 (4 + 3*(b:ℝ))

theorem nondominated (a b : ℕ) (hS : storage a ≤ storage b) (hE : error a ≤ error b) :
    a = b := by
  have h₁ := (Real.logb_le_logb (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<4+3*(a:ℝ)) (by positivity : (0:ℝ)<4+3*(b:ℝ))).1 hS
  unfold error at hE
  have ha : (a:ℝ) ≤ b := by linarith
  have hb : (b:ℝ) ≤ a := by linarith
  exact_mod_cast (le_antisymm ha hb)

noncomputable def weighted (u v : ℝ) (b : ℕ) : ℝ := u*storage b + v*error b

theorem interior_not_supported {b : ℕ} (h₁ : 1 < b) (h₄ : b < 4)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : u ≠ 0 ∨ v ≠ 0) :
    min (weighted u v 1) (weighted u v 4) < weighted u v b := by
  by_cases uz : u = 0
  · have vp : 0 < v := lt_of_le_of_ne hv (Ne.symm (hn.resolve_left (fun e => e uz)))
    refine lt_of_le_of_lt (min_le_right ..) ?_
    have ℓ : (b:ℝ)<4 := by exact_mod_cast h₄
    simpa [weighted,uz,error] using (mul_lt_mul_of_pos_left
      (by norm_num; linarith : (1-(4:ℝ)/4) < 1-(b:ℝ)/4) vp)
  have up : 0 < u := lt_of_le_of_ne hu (Ne.symm uz)
  let x : ℝ := (4-(b:ℝ))/3
  let y : ℝ := ((b:ℝ)-1)/3
  have b₁ : (1:ℝ)<b := by exact_mod_cast h₁
  have b₄ : (b:ℝ)<4 := by exact_mod_cast h₄
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hxy : x+y=1 := by dsimp [x,y]; ring
  have mix : x*7+y*16 = 4+3*(b:ℝ) := by dsimp [x,y]; ring
  have hs : x*storage 1 + y*storage 4 < storage b := by
    have h := strictConcaveOn_log_Ioi.2
      (show (7:ℝ) ∈ Set.Ioi 0 by norm_num) (show (16:ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num : (7:ℝ) ≠ 16) hx hy hxy
    change x*Real.log 7+y*Real.log 16 < Real.log (x*7+y*16) at h
    rw [mix] at h
    have h' := (div_lt_div_right (Real.log_pos (show (1:ℝ)<2 by norm_num))).2 h
    unfold storage Real.logb
    norm_num
    convert h' using 1; ring
  have he : x*error 1 + y*error 4 = error b := by
    simp [error,x,y]; ring
  have hweighted : x*weighted u v 1 + y*weighted u v 4 < weighted u v b := by
    unfold weighted
    have h := mul_lt_mul_of_pos_left hs up
    calc
      _ = u*(x*storage 1+y*storage 4)+v*(x*error 1+y*error 4) := by ring
      _ < _ := by rw [he]; exact add_lt_add_right h _
  let z := min (weighted u v 1) (weighted u v 4)
  have hz : z ≤ x*weighted u v 1 + y*weighted u v 4 := calc
    z = x*z+y*z := by rw [←add_mul,hxy,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) hx.le)
                         (mul_le_mul_of_nonneg_left (min_le_right ..) hy.le)
  exact lt_of_le_of_lt hz hweighted

end GSD34.ResetCalibration
