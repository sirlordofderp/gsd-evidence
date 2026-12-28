import Mathlib.Data.Fintype.Card
namespace Review.Policy
variable {H Q R W V A : Type}

theorem common_state [Nonempty R] (cell : H → Q) (ok : H → R → Prop) :
    (∃ g : Q → R, ∀ h, ok h (g (cell h))) ↔
    ∀ q, (∃ h, cell h = q) → ∃ r, ∀ h, cell h = q → ok h r := by
  constructor
  · rintro ⟨g,hg⟩ q _
    exact ⟨g q, fun h he => he ▸ hg h⟩
  · intro h
    classical
    have allq (q : Q) : ∃ r, ∀ x, cell x = q → ok x r := by
      by_cases used : ∃ x, cell x = q
      · exact h q used
      · exact ⟨Classical.arbitrary _, fun x hx => (used ⟨x,hx⟩).elim⟩
    exact ⟨fun q => (allq q).choose, fun x => (allq (cell x)).choose_spec x rfl⟩

theorem recode [Nonempty R] (cell : H → Q) (target : H → R) :
    (∃ g : Q → R, ∀ h, g (cell h) = target h) ↔
    ∀ x y, cell x = cell y → target x = target y := by
  rw [common_state cell (fun h r => r = target h)]
  constructor
  · intro h x y e
    obtain ⟨r,k⟩ := h (cell y) ⟨y,rfl⟩
    exact (k x e).symm.trans (k y rfl)
  · rintro h q ⟨x,hx⟩
    exact ⟨target x, fun y hy => h x y (hx.trans hy.symm)⟩

def Valid (S : H → W → Prop) (G : H → W → V) (e : H → Q) :=
  ∀ x y w, S x w → S y w → G x w ≠ G y w → e x ≠ e y

theorem decode [Nonempty V] (S : H → W → Prop) (G : H → W → V) (e : H → Q) :
    (∃ d : Q → W → V, ∀ x w, S x w → d (e x) w = G x w) ↔ Valid S G e := by
  constructor
  · rintro ⟨d,hd⟩ x y w sx sy diff same
    exact diff ((hd x w sx).symm.trans ((congrArg (fun q => d q w) same).trans (hd y w sy)))
  · intro h
    let I := {p : H × W // S p.1 p.2}
    let cell := fun p : I => (e p.val.1,p.val.2)
    let f := fun p : I => G p.val.1 p.val.2
    have k : ∀ x y, cell x = cell y → f x = f y := by
      rintro ⟨⟨x,u⟩,sx⟩ ⟨⟨y,v⟩,sy⟩ eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      change u = v at b
      subst v
      exact Classical.byContradiction fun no => h x y u sx sy no a
    obtain ⟨d,hd⟩ := (recode cell f).mpr k
    exact ⟨fun q w => d (q,w),fun x w hw => hd ⟨(x,w),hw⟩⟩

theorem typed_step [Nonempty A] [Nonempty V] [Nonempty R]
    (e : H → Q) (allowed : H → A → Prop) (out : H → V)
    (seen : H → A → W → Prop) (edge : H → A → W → R) :
    (∃ (a : Q → A) (v : Q → V) (d : Q → W → R),
      ∀ x, allowed x (a (e x)) ∧ v (e x) = out x ∧
        ∀ w, seen x (a (e x)) w → d (e x) w = edge x (a (e x)) w) ↔
    (∃ a : Q → A, (∀ x, allowed x (a (e x))) ∧
       (∀ x y, e x = e y → out x = out y) ∧
       Valid (fun x => seen x (a (e x))) (fun x => edge x (a (e x))) e) := by
  constructor
  · rintro ⟨a,v,d,h⟩
    exact ⟨a, fun x => (h x).1, (recode e out).mp ⟨v, fun x => (h x).2.1⟩,
      (decode _ _ e).mp ⟨d, fun x => (h x).2.2⟩⟩
  · rintro ⟨a,ha,hv,hd⟩
    obtain ⟨v,hv'⟩ := (recode e out).mpr hv
    obtain ⟨d,hd'⟩ := (decode _ _ e).mpr hd
    exact ⟨a,v,d,fun x => ⟨ha x,hv' x,hd' x⟩⟩

theorem triple :
    (∀ i j : Fin 3, ∃ r : Fin 3, r ≠ i ∧ r ≠ j) ∧
    ¬ ∃ r : Fin 3, ∀ i : Fin 3, r ≠ i := by decide

#print axioms common_state
#print axioms recode
#print axioms decode
#print axioms typed_step
#print axioms triple
end Review.Policy
