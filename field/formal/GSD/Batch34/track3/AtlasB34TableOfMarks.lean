import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! BRG-033. Exact left-coset probes for finite named actions. -/
namespace GSD34.TableOfMarks

open MulAction
open scoped BigOperators

variable {G X : Type*} [Group G] [MulAction G X]

private def FixedMap (H : Subgroup G) (x : fixedPoints H X) :
    (G ⧸ H) →[G] X where
  toFun q := Quotient.liftOn' q (fun g : G => g • x.val) (by
    intro a b hab
    have hm : a⁻¹*b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have hf : (a⁻¹*b) • x.val = x.val := x.property ⟨_,hm⟩
    calc
      a • x.val = a • ((a⁻¹*b) • x.val) := congrArg _ hf.symm
      _ = b • x.val := by rw [← mul_smul, mul_inv_cancel_left])
  map_smul' g q := Quotient.inductionOn' q fun a => mul_smul g a x.val

/-- Evaluation at the identity coset, with explicit inverse given by translates. -/
def evaluation (H : Subgroup G) : ((G ⧸ H) →[G] X) ≃ fixedPoints H X where
  toFun f := ⟨f ((1 : G) : G ⧸ H), fun h => by
    change (h.val : G) • f ((1 : G) : G ⧸ H) = f ((1 : G) : G ⧸ H)
    rw [← f.map_smul]
    congr 1
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq]
    simp [H.inv_mem h.property]⟩
  invFun := FixedMap H
  left_inv f := by
    ext q
    induction q using Quotient.inductionOn' with
    | _ a =>
      change a • f ((1 : G) : G ⧸ H) = f (a : G ⧸ H)
      rw [← f.map_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  right_inv x := Subtype.ext (one_smul G x.val)

theorem evaluation_identity (H : Subgroup G) (f : (G ⧸ H) →[G] X) :
    (evaluation H f).val = f ((1 : G) : G ⧸ H) := rfl

/-- This uses left cosets even when the subgroup is not normal. -/
theorem coset_fixed_iff (H K : Subgroup G) (g : G) :
    (g : G ⧸ K) ∈ fixedPoints H (G ⧸ K) ↔ ∀ h ∈ H, g⁻¹ * h * g ∈ K := by
  change (∀ h : H, ((h.val * g : G) : G ⧸ K) = g) ↔ _
  simp only [QuotientGroup.eq, mul_inv_rev, mul_assoc]
  constructor
  · intro Hh h hh
    have a := Hh ⟨h⁻¹,H.inv_mem hh⟩
    simpa using a
  · intro Hh h
    exact Hh h.val⁻¹ (H.inv_mem h.prop)

private def conjSub (g : G) (H : Subgroup G) := H.map (MulAut.conj g).toMonoidHom

private theorem translated_le (H K : Subgroup G) (g : G)
    (h : (g : G ⧸ K) ∈ fixedPoints H (G ⧸ K)) : conjSub g⁻¹ H ≤ K := by
  rintro _ ⟨a,ha,rfl⟩
  simpa [MulAut.conj_apply] using (coset_fixed_iff H K g).mp h a ha

private theorem card_conj [Finite G] (H : Subgroup G) (g : G) :
    Nat.card (conjSub g H) = Nat.card H :=
  (Nat.card_congr (H.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm

private theorem eq_of_sub_card [Finite G] {H K : Subgroup G}
    (h : H ≤ K) (hc : Nat.card H = Nat.card K) : H = K := by
  classical
  let f : H → K := fun x => ⟨x.val, h x.prop⟩
  have hi : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun z : K => z.val) h)
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite K
  have eqc : Fintype.card H = Fintype.card K := by simpa only [Nat.card_eq_fintype_card] using hc
  have hs : Function.Surjective f := (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq eqc)).mp hi
  apply le_antisymm h
  intro x hx
  obtain ⟨y,hy⟩ := hs ⟨x,hx⟩
  have hy' : y.val = x := congrArg (fun z : K => z.val) hy
  exact hy' ▸ y.prop

/-- A nonzero mark forces an embedding of the row subgroup in a conjugate of the column
subgroup; in particular equal sizes force the same conjugacy class. -/
theorem mark_support [Finite G] (H K : Subgroup G)
    (h : Nonempty (fixedPoints H (G ⧸ K))) :
    Nat.card H ≤ Nat.card K ∧
      (Nat.card H = Nat.card K → ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K) := by
  obtain ⟨⟨q,hq⟩⟩ := h
  induction q using Quotient.inductionOn' with
  | _ g =>
    have hl := translated_le H K g hq
    refine ⟨?_, fun hc => ⟨g⁻¹, eq_of_sub_card hl ((card_conj H g⁻¹).trans hc)⟩⟩
    rw [← card_conj H g⁻¹]
    exact Nat.card_le_card_of_injective (fun x : conjSub g⁻¹ H => (⟨x.val,hl x.prop⟩ : K))
      (fun _ _ h => Subtype.ext (congrArg (fun z : K => z.val) h))

theorem diagonal_coset_iff_normalizer [Finite G] (H : Subgroup G) (g : G) :
    (g : G ⧸ H) ∈ fixedPoints H (G ⧸ H) ↔ g ∈ H.normalizer := by
  rw [Subgroup.mem_normalizer_iff'']
  refine ⟨fun hf h => ⟨(coset_fixed_iff H H g).mp hf h, ?_⟩, ?_⟩
  · intro hh
    have eq := eq_of_sub_card (translated_le H H g hf) (card_conj H g⁻¹)
    have hm : g⁻¹*h*g ∈ conjSub g⁻¹ H := eq.symm ▸ hh
    obtain ⟨k,hk,he⟩ := hm
    have he' : g⁻¹*k*g = g⁻¹*h*g := by
      simpa [MulAut.conj_apply] using he
    have : k = h := mul_left_cancel (mul_right_cancel he')
    exact this ▸ hk
  · intro he
    exact (coset_fixed_iff H H g).mpr fun h => (he h).mp

/-- The subgroup normalizer supplies exactly the fixed cosets on the diagonal. -/
theorem diagonal_mark_index [Finite G] (H : Subgroup G) :
    Nat.card (fixedPoints H (G ⧸ H)) = H.relindex H.normalizer := by
  let T : Subgroup G := H.normalizer
  let q : (T ⧸ H.subgroupOf T) ↪ (G ⧸ H) :=
    { toFun := Quotient.map' Subtype.val (by
        intro a b h
        apply QuotientGroup.leftRel_apply.mpr
        exact (@QuotientGroup.leftRel_apply T _ (H.subgroupOf T) a b).mp h)
      inj' := Quotient.ind₂' (by
        intro a b h
        apply Quotient.sound'
        apply QuotientGroup.leftRel_apply.mpr
        exact (@QuotientGroup.eq G _ H a.val b.val).mp h) }
  let f : (T ⧸ H.subgroupOf T) → fixedPoints H (G ⧸ H) := fun x =>
    ⟨q x, by
      induction x using Quotient.inductionOn' with
      | _ g => exact (diagonal_coset_iff_normalizer H g.val).mpr g.prop⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact q.injective (congrArg (fun a : fixedPoints H (G ⧸ H) => a.val) h)
    · rintro ⟨t,ht⟩
      induction t using Quotient.inductionOn' with
      | _ g =>
        exact ⟨Quotient.mk'' (⟨g,(diagonal_coset_iff_normalizer H g).mp ht⟩ : T), Subtype.ext rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

noncomputable def marks {ι : Type*} (H : ι → Subgroup G) : Matrix ι ι ℚ :=
  fun i j => Nat.card (fixedPoints (H i) (G ⧸ H j))

/-- For any list of distinct conjugacy-class representatives enumerated by nondecreasing
subgroup size, the rational mark matrix is upper triangular with positive diagonal. -/
theorem triangular_marks [Finite G] {ι : Type*} [LinearOrder ι] (H : ι → Subgroup G)
    (ordered : Monotone fun i => Nat.card (H i))
    (distinct : ∀ (i j : ι), i ≠ j → ∀ g : G, (H i).map (MulAut.conj g).toMonoidHom ≠ H j) :
    (marks H).BlockTriangular id ∧ ∀ i, 0 < marks H i i := by
  constructor
  · intro i j h
    change j < i at h
    have he : IsEmpty (fixedPoints (H i) (G ⧸ H j)) := ⟨fun x => by
      have ⟨hn,hs⟩ := mark_support (H i) (H j) ⟨x⟩
      obtain ⟨g,hg⟩ := hs (le_antisymm hn (ordered h.le))
      exact distinct i j (ne_of_gt h) g hg⟩
    haveI := he
    simp [marks]
  · intro i
    haveI : Nonempty (fixedPoints (H i) (G ⧸ H i)) :=
      ⟨⟨((1 : G) : G ⧸ H i), (diagonal_coset_iff_normalizer (H i) 1).mpr (Subgroup.one_mem _)⟩⟩
    change 0 < ((Nat.card (fixedPoints (H i) (G ⧸ H i)) : ℕ) : ℚ)
    exact_mod_cast (Nat.card_pos (α := fixedPoints (H i) (G ⧸ H i)))

/-- The exact table has a unique rational solution for any rational record vector. -/
theorem rational_solution_unique [Finite G] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (H : ι → Subgroup G) (ordered : Monotone fun i => Nat.card (H i))
    (distinct : ∀ (i j : ι), i ≠ j → ∀ g : G, (H i).map (MulAut.conj g).toMonoidHom ≠ H j)
    (v : ι → ℚ) :
    ∃! c : ι → ℚ, ∀ i, (∑ j, (Nat.card (fixedPoints (H i) (G ⧸ H j)) : ℚ) * c j) = v i := by
  have ⟨htri,hd⟩ := triangular_marks H ordered distinct
  have hdet : (marks H).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hd i)
  have hu := (Matrix.isUnit_iff_isUnit_det (A := marks H)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu v
  refine ⟨c, fun i => congrFun hc i, ?_⟩
  intro d hd'
  exact hi ((funext hd').trans hc.symm)

/-- A carrier of a disjoint union of copies of named transitive orbits. -/
def OrbitSum {ι : Type*} (H : ι → Subgroup G) (c : ι → ℕ) :=
  Σ i, Fin (c i) × (G ⧸ H i)

instance orbitSumAction {ι : Type*} (H : ι → Subgroup G) (c : ι → ℕ) :
    MulAction G (OrbitSum H c) where
  smul g x := ⟨x.1,x.2.1,g • x.2.2⟩
  one_smul := by rintro ⟨i,k,x⟩; change (⟨i,k, (1 : G) • x⟩ : OrbitSum H c) = _; rw [one_smul]
  mul_smul := by intro g h; rintro ⟨i,k,x⟩; change (⟨i,k, (g*h) • x⟩ : OrbitSum H c) = _; rw [mul_smul]; rfl

instance orbitSumFinite [Finite G] {ι : Type*} [Finite ι] (H : ι → Subgroup G) (c : ι → ℕ) :
    Finite (OrbitSum H c) := inferInstanceAs (Finite (Σ i, Fin (c i) × (G ⧸ H i)))

private def fixedOrbitSumEquiv {ι : Type*} (H : ι → Subgroup G) (c : ι → ℕ) (K : Subgroup G) :
    fixedPoints K (OrbitSum H c) ≃ Σ i, Fin (c i) × fixedPoints K (G ⧸ H i) where
  toFun := fun ⟨⟨i,k,x⟩,hx⟩ => ⟨i,k,⟨x,fun g => by
    have he := hx g
    change (⟨i,k, g.val • x⟩ : OrbitSum H c) = ⟨i,k,x⟩ at he
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩⟩
  invFun := fun ⟨i,k,⟨x,hx⟩⟩ => ⟨⟨i,k,x⟩,fun g => by
    change (⟨i,k,g.val • x⟩ : OrbitSum H c) = ⟨i,k,x⟩
    have hxy : g.val • x = x := hx g
    rw [hxy]⟩
  left_inv := by rintro ⟨⟨i,k,x⟩,hx⟩; rfl
  right_inv := by rintro ⟨i,k,⟨x,hx⟩⟩; rfl

/-- Exact record for the nonnegative-integer multiplicity vector. No rounded counts. -/
theorem orbit_sum_counts [Finite G] {ι : Type*} [Fintype ι]
    (H : ι → Subgroup G) (c : ι → ℕ) (K : Subgroup G) :
    Nat.card (fixedPoints K (OrbitSum H c)) =
      ∑ i, Nat.card (fixedPoints K (G ⧸ H i)) * c i := by
  classical
  letI (i : ι) := Fintype.ofFinite (fixedPoints K (G ⧸ H i))
  rw [Nat.card_congr (fixedOrbitSumEquiv H c K),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card,mul_comm]

/-- A rational solution whose coordinates are natural-number casts is realized
by an actual finite action, not merely a formal integer combination. -/
theorem realize_natural_solution [Finite G] {ι : Type*} [Fintype ι]
    (H : ι → Subgroup G) (v : ι → ℚ) (c : ι → ℕ)
    (h : ∀ i, (∑ j, (Nat.card (fixedPoints (H i) (G ⧸ H j)) : ℚ) * (c j : ℚ)) = v i) :
    ∀ i, (Nat.card (fixedPoints (H i) (OrbitSum H c)) : ℚ) = v i := by
  intro i
  rw [orbit_sum_counts H c]
  exact_mod_cast h i

private theorem stabilizer_rebase (H : Subgroup G) (x : X) (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = stabilizer G x) :
    stabilizer G (g⁻¹ • x) = H := by
  rw [stabilizer_smul_eq_stabilizer_map_conj,← h,Subgroup.map_map]
  convert H.map_id using 2
  ext a
  simp [MulAut.conj_apply, mul_assoc]

private def qclass : X → orbitRel.Quotient G X := Quotient.mk''

private theorem class_smul (x : X) (g : G) :
    qclass (g • x) = qclass (G:=G) x := Quotient.sound' ⟨g,rfl⟩

private noncomputable def orbitFiber (o : orbitRel.Quotient G X) (x : X) (hx : qclass x = o) :
    (G ⧸ stabilizer G x) ≃ {y // qclass y = o} :=
  (orbitEquivQuotientStabilizer G x).symm.trans (Equiv.subtypeEquivRight fun y => by
    rw [← hx]
    exact (orbitRel.Quotient.mem_orbit (x:=qclass (G:=G) x)))

private theorem orbitFiber_smul (o : orbitRel.Quotient G X) (x : X) (hx : qclass x = o)
    (g : G) (q : G ⧸ stabilizer G x) :
    (orbitFiber o x hx (g • q)).val = g • (orbitFiber o x hx q).val := by
  induction q using Quotient.inductionOn' with
  | _ a => exact mul_smul g a x

private theorem cast_smul (H K : Subgroup G) (h : H = K) (g : G) (x : G ⧸ H) :
    cast (congrArg (fun T : Subgroup G => G ⧸ T) h) (g • x) =
      g • cast (congrArg (fun T : Subgroup G => G ⧸ T) h) x := by
  cases h
  rfl

private noncomputable def relabelFiber {ι Ω : Type*} (l : Ω → ι) (Y : ι → Type*)
    (n : ι → ℕ) (c : ∀ i, Fin (n i) ≃ { o // l o = i }) :
    (Σ i, Fin (n i) × Y i) ≃ Σ o, Y (l o) :=
  calc
    _ ≃ Σ i, Σ _o : {o // l o = i}, Y i :=
     Equiv.sigmaCongrRight fun i => (Equiv.prodCongr (c i) (Equiv.refl _)).trans
       (Equiv.sigmaEquivProd _ _).symm
    _ ≃ Σ p : (Σ i, {o // l o = i}), Y p.1 := (Equiv.sigmaAssoc _).symm
    _ ≃ Σ p : (Σ i, {o // l o = i}), Y (l p.2.val) :=
      Equiv.sigmaCongrRight fun p => Equiv.cast (congrArg Y p.2.prop.symm)
    _ ≃ Σ o, Y (l o) := Equiv.sigmaCongrLeft (β := fun o : Ω => Y (l o)) (Equiv.sigmaFiberEquiv l)

/-- Assuming every subgroup class is represented, any finite action admits the orbit
normal form: one copy of the indicated left coset action for each of its orbits. -/
theorem finite_orbit_normal_form [Finite X] {ι : Type*} (H : ι → Subgroup G)
    (cover : ∀ K : Subgroup G, ∃ (i : ι) (g : G), (H i).map (MulAut.conj g).toMonoidHom = K) :
    ∃ c : ι → ℕ, ∃ e : OrbitSum H c ≃ X, ∀ (g : G) x, e (g • x) = g • e x := by
  classical
  let Ω := orbitRel.Quotient G X
  choose l g hg using fun o : Ω => cover (stabilizer G o.out')
  let x (o : Ω) : X := (g o)⁻¹ • o.out'
  have hx (o : Ω) : qclass (x o) = o := (class_smul o.out' (g o)⁻¹).trans (Quotient.out_eq' o)
  have hxH (o : Ω) : H (l o) = stabilizer G (x o) := (stabilizer_rebase _ _ _ (hg o)).symm
  let F (o : Ω) : (G ⧸ H (l o)) ≃ {y // qclass y = o} :=
    (Equiv.cast (congrArg (fun K : Subgroup G => G ⧸ K) (hxH o))).trans (orbitFiber o (x o) (hx o))
  have hF (o : Ω) (k : G) (q : G ⧸ H (l o)) :
      (F o (k • q)).val = k • (F o q).val := by
    dsimp [F]
    rw [cast_smul _ _ (hxH o)]
    exact orbitFiber_smul o (x o) (hx o) k _
  let c (i : ι) := Nat.card { o : Ω // l o = i }
  let cs (i : ι) : Fin (c i) ≃ {o : Ω // l o = i} := by
    letI := Fintype.ofFinite {o : Ω // l o = i}
    exact Fintype.equivOfCardEq (by simp [c,Nat.card_eq_fintype_card])
  let ff := relabelFiber l (fun i => G ⧸ H i) c cs
  let E := (Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv (qclass (G:=G)))
  refine ⟨c,ff.trans E,?_⟩
  intro k
  rintro ⟨i,j,q⟩
  change E (ff ⟨i,j,k • q⟩) = k • E (ff ⟨i,j,q⟩)
  dsimp [ff,relabelFiber,E]
  generalize hxj : cs i j = z
  rcases z with ⟨o,ho⟩
  cases ho
  exact hF o k q

private theorem equiv_fixed_counts {Y : Type*} [MulAction G Y] (K : Subgroup G)
    (e : X ≃ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    Nat.card (fixedPoints K X) = Nat.card (fixedPoints K Y) := by
  apply Nat.card_congr
  refine e.subtypeEquiv fun x => ?_
  change (∀ g : K, g.val • x = x) ↔ ∀ g : K, g.val • e x = e x
  simp only [← he, e.injective.eq_iff]

/-- Every finite action solves the mark equations with its nonnegative orbit
multiplicities. Combined with `realize_natural_solution`, this is the exact
compatibility test: the unique rational solution must be natural-valued. -/
theorem finite_actions_give_natural_solution [Finite G] [Finite X]
    {ι : Type*} [Fintype ι] (H : ι → Subgroup G)
    (cover : ∀ K : Subgroup G, ∃ (i : ι) (g : G), (H i).map (MulAut.conj g).toMonoidHom = K) :
    ∃ c : ι → ℕ, ∀ i, (∑ j, (Nat.card (fixedPoints (H i) (G ⧸ H j)) : ℚ) * (c j : ℚ)) =
      (Nat.card (fixedPoints (H i) X) : ℚ) := by
  obtain ⟨c,e,he⟩ := finite_orbit_normal_form (X:=X) H cover
  refine ⟨c,fun i => ?_⟩
  rw [← equiv_fixed_counts (H i) e he, orbit_sum_counts H c]
  simp

/-- Exact fixed-point counts on the full subgroup-conjugacy list classify
finite actions up to an equivariant bijection. -/
theorem finite_actions_classified [Finite G] [Finite X] {Y : Type*} [MulAction G Y] [Finite Y]
    {ι : Type*} [Fintype ι] [LinearOrder ι] (H : ι → Subgroup G)
    (ordered : Monotone fun i => Nat.card (H i))
    (distinct : ∀ (i j : ι), i ≠ j → ∀ g : G, (H i).map (MulAut.conj g).toMonoidHom ≠ H j)
    (cover : ∀ K : Subgroup G, ∃ (i : ι) (g : G), (H i).map (MulAut.conj g).toMonoidHom = K) :
    (∀ i, Nat.card (fixedPoints (H i) X) = Nat.card (fixedPoints (H i) Y)) ↔
      ∃ e : X ≃ Y, ∀ (g : G) x, e (g • x) = g • e x := by
  refine ⟨fun hc => ?_, fun ⟨e,he⟩ i => equiv_fixed_counts (H i) e he⟩
  obtain ⟨c,e,he⟩ := finite_orbit_normal_form (X:=X) H cover
  obtain ⟨d,f,hf⟩ := finite_orbit_normal_form (X:=Y) H cover
  obtain ⟨s,_,hu⟩ := rational_solution_unique H ordered distinct (fun i => Nat.card (fixedPoints (H i) X))
  have ec : (fun i => (c i : ℚ)) = s := hu _ fun i => by
    rw [← equiv_fixed_counts (H i) e he, orbit_sum_counts H c]
    simp
  have ed : (fun i => (d i : ℚ)) = s := hu _ fun i => by
    rw [hc, ← equiv_fixed_counts (H i) f hf, orbit_sum_counts H d]
    simp
  have cd : c = d := by
    funext i
    exact_mod_cast congrFun (ec.trans ed.symm) i
  subst d
  refine ⟨e.symm.trans f, fun g x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  simp [← he, ← hf]

end GSD34.TableOfMarks
