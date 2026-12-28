import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.Basic

/-! BRG-029. A fixed action; independent group elements and independently selected ports.
We extend by exchanging entire matched transitive orbits, not by assuming an
equivariant bijection between the residual components. -/

namespace GSD33.OrbitTransport

variable {G X : Type*} [Group G] [MulAction G X]

private def Reaches (G : Type*) {X : Type*} [Group G] [MulAction G X] (a x : X) :=
  ∃ g : G, g • a = x

private def SameTests (G : Type*) {X : Type*} [Group G] [MulAction G X] (a b : X) :=
  ∀ g h : G, g • a = h • a ↔ g • b = h • b

private theorem reaches_translate (a x : X) (k : G) :
    Reaches G a (k • x) ↔ Reaches G a x := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨k⁻¹*g, by rw [mul_smul, hg, inv_smul_smul]⟩
  · rintro ⟨g,rfl⟩
    exact ⟨k*g, mul_smul _ _ _⟩

private theorem separated_orbits (a b : X) (i j : G)
    (h : ¬ Reaches G a (i • b)) : ¬ Reaches G b (j • a) := by
  rintro ⟨k,hk⟩
  apply h
  refine ⟨i*(k⁻¹*j), ?_⟩
  rw [mul_smul, mul_smul, ← hk, inv_smul_smul]

private noncomputable def patch (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (a b x : X) : X := by
  classical
  exact if h : Reaches G a x then h.choose • b
        else if h : Reaches G b x then h.choose • a else x

private theorem patch_first (a b : X) (h : SameTests G a b) (g : G) :
    patch G a b (g • a) = g • b := by
  classical
  have ha : Reaches G a (g • a) := ⟨g, rfl⟩
  simpa [patch, ha] using (h ha.choose g).mp ha.choose_spec

private theorem patch_second (a b : X) (h : SameTests G a b) (g : G)
    (ha : ¬Reaches G a (g • b)) : patch G a b (g • b) = g • a := by
  classical
  have hb : Reaches G b (g • b) := ⟨g, rfl⟩
  simpa [patch, ha, hb] using (h hb.choose g).mpr hb.choose_spec

private theorem patch_outside (a b x : X) (ha : ¬Reaches G a x) (hb : ¬Reaches G b x) :
    patch G a b x = x := by classical simp [patch, ha, hb]

private theorem patch_inverse (a b x : X) (h : SameTests G a b) :
    patch G b a (patch G a b x) = x := by
  have hr : SameTests G b a := fun g k => (h g k).symm
  by_cases ha : Reaches G a x
  · obtain ⟨g,rfl⟩ := ha
    rw [patch_first a b h, patch_first b a hr]
  · by_cases hb : Reaches G b x
    · obtain ⟨g,rfl⟩ := hb
      rw [patch_second a b h g ha, patch_second b a hr g (separated_orbits a b g g ha)]
    · rw [patch_outside a b x ha hb, patch_outside b a x hb ha]

private theorem patch_commutes (a b x : X) (h : SameTests G a b) (k : G) :
    patch G a b (k • x) = k • patch G a b x := by
  by_cases ha : Reaches G a x
  · obtain ⟨g,rfl⟩ := ha
    rw [← mul_smul, patch_first a b h, patch_first a b h, mul_smul]
  · by_cases hb : Reaches G b x
    · obtain ⟨g,rfl⟩ := hb
      have hn : ¬Reaches G a ((k*g) • b) := by
        rw [mul_smul, reaches_translate]
        exact ha
      rw [← mul_smul, patch_second a b h (k*g) hn, patch_second a b h g ha, mul_smul]
    · rw [patch_outside a b x ha hb, patch_outside a b (k • x)
            (fun he => ha ((reaches_translate a x k).mp he))
            (fun he => hb ((reaches_translate b x k).mp he))]

/-- Match a transitive orbit, leaving every point outside the two involved orbits fixed.
When these are disjoint, the return map on the opposite orbit is the inverse. -/
theorem match_orbit (a b : X)
    (h : ∀ g k : G, g • a = k • a ↔ g • b = k • b) :
    ∃ e : Equiv.Perm X, (∀ k : G, ∀ x, e (k • x) = k • e x) ∧ e a = b ∧
      ∀ x, (¬∃ k : G, k • a = x) → (¬∃ k : G, k • b = x) → e x = x := by
  let e : Equiv.Perm X :=
    ⟨patch G a b, patch G b a, fun x => patch_inverse a b x h,
      fun x => patch_inverse b a x (fun g k => (h g k).symm)⟩
  refine ⟨e, fun k x => patch_commutes a b x h k, ?_, fun x => patch_outside a b x⟩
  simpa [e] using patch_first a b h (1:G)

private def Records (G : Type*) {X : Type*} [Group G] [MulAction G X] (K : Finset (X × X)) :=
  ∀ p ∈ K, ∀ q ∈ K, ∀ g h : G, g • p.1 = h • q.1 ↔ g • p.2 = h • q.2

private theorem align (K : Finset (X × X)) (H : Records G K) :
    ∃ e : Equiv.Perm X, (∀ k : G, ∀ x, e (k • x) = k • e x) ∧
      ∀ q ∈ K, e q.1 = q.2 := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨Equiv.refl X, fun _ _ => rfl, by simp⟩
  | @insert p S _ ih =>
    have hp := Finset.mem_insert_self p S
    obtain ⟨e,he,hs⟩ := ih (fun u hu v hv => H u (Finset.mem_insert_of_mem hu)
                                                   v (Finset.mem_insert_of_mem hv))
    by_cases already : e p.1 = p.2
    · exact ⟨e, he, fun q hq => (Finset.mem_insert.mp hq).elim
                  (fun eq => eq ▸ already) (hs q)⟩
    · have test : ∀ g k : G, g • e p.1 = k • e p.1 ↔ g • p.2 = k • p.2 := by
        intro g k
        rw [← he, ← he, e.injective.eq_iff]
        exact H p hp p hp g k
      obtain ⟨f,hf,fp,hout⟩ := match_orbit (e p.1) p.2 test
      refine ⟨e.trans f, fun k x => by simp only [Equiv.trans_apply,he,hf], ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact fp
      · change f (e q.1) = q.2
        rw [hs q hq]
        have pair : ∀ g : G, g • (e p.1) = q.2 ↔ g • p.2 = q.2 := by
          intro g
          calc g • (e p.1) = q.2 ↔ g • p.1 = q.1 := by rw [← he, ← hs q hq, e.injective.eq_iff]
               _ ↔ g • p.2 = q.2 := by
                  simpa only [one_smul] using H p hp q (Finset.mem_insert_of_mem hq) g 1
        apply hout
        · rintro ⟨g,hg⟩
          exact already ((MulAction.injective g) (hg.trans ((pair g).mp hg).symm))
        · rintro ⟨g,hg⟩
          exact already ((MulAction.injective g) (((pair g).mpr hg).trans hg.symm))

/-- Independent transformed-port equality tests classify tuples up to an ambient
equivariant permutation, on a single fixed finite carrier (no bound on port indices). -/
theorem same_records_iff_global {I : Type*} [Finite X] (u v : I → X) :
    (∀ i j : I, ∀ g h : G, g • u i = h • u j ↔ g • v i = h • v j) ↔
    ∃ e : Equiv.Perm X, (∀ k : G, ∀ x, e (k • x) = k • e x) ∧
      ∀ i, e (u i) = v i := by
  classical
  let K := (Set.range (fun i => (u i, v i))).toFinite.toFinset
  have mem (q : X × X) : q ∈ K ↔ ∃ i, (u i, v i) = q := Set.Finite.mem_toFinset _
  constructor
  · intro H
    have hr : Records G K := by
      intro p hp q hq
      rcases (mem p).mp hp with ⟨i,rfl⟩
      rcases (mem q).mp hq with ⟨j,rfl⟩
      exact H i j
    obtain ⟨e,he,hp⟩ := align K hr
    exact ⟨e, he, fun i => hp _ ((mem _).mpr ⟨i,rfl⟩)⟩
  · rintro ⟨e,he,hp⟩ i j g h
    rw [← hp, ← hp, ← he, ← he, e.injective.eq_iff]

/-- In particular no missing equivariant equivalence of orbit complements is assumed:
any equivariant bijection of invariant subsets extends pointwise by the preceding construction. -/
theorem extend_invariant_equiv [Finite X] (A B : Set X)
    (ha : ∀ (g : G) x, x ∈ A → g • x ∈ A)
    (f : A ≃ B) (hf : ∀ (g : G) (x : A), (f ⟨g • x.val, ha g _ x.property⟩).val = g • (f x).val) :
    ∃ e : Equiv.Perm X, (∀ k : G, ∀ x, e (k • x) = k • e x) ∧
      ∀ x : A, e x.val = (f x).val := by
  apply (same_records_iff_global (G:=G) (fun x : A => x.val) (fun x => (f x).val)).mp
  intro i j g h
  rw [← hf, ← hf, ← Subtype.ext_iff, f.injective.eq_iff, Subtype.ext_iff]

/-- In the regular left action, right translation moves any proposed origin to any other. -/
theorem free_shifts_hide_origin (a b : G) :
    ∃ e : Equiv.Perm G, (∀ k x : G, e (k*x) = k * e x) ∧ e a = b := by
  let e : Equiv.Perm G := Equiv.mulRight (a⁻¹*b)
  exact ⟨e, fun k x => mul_assoc _ _ _, by change a * (a⁻¹*b) = b; simp⟩

end GSD33.OrbitTransport
