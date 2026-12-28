import MathlibRobustLinear

namespace UCFH.RobustLinear
open UCFH.BinaryCover UCFH.RobustCounting

def dist : List Bit → List Bit → ℕ
  | a :: as, b :: bs => (if a = b then 0 else 1) + dist as bs
  | _, _ => 0

theorem dist_triangle {a b c : List Bit}
    (hab : a.length = b.length) (hbc : b.length = c.length) :
    dist a c ≤ dist a b + dist b c := by
  induction a generalizing b c with
  | nil =>
    simp [dist]
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hbc
      | cons z zs =>
        have h := ih (by simpa using hab : xs.length = ys.length)
          (by simpa using hbc : ys.length = zs.length)
        by_cases hxy : x = y
        · subst y
          by_cases hxz : x = z <;> simp [dist, hxz] <;> omega
        · by_cases hyz : y = z
          · subst z
            simp [dist, hxy]
            omega
          · by_cases hxz : x = z <;> simp [dist, hxy, hyz, hxz] <;> omega

theorem dist_symm (a b : List Bit) : dist a b = dist b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp [dist, eq_comm, ih]

variable {V I : Type*}

theorem dist_map (probes : List V) (f g : V → Bit) :
    dist (probes.map f) (probes.map g) =
      (probes.filter fun x => decide (f x ≠ g x)).length := by
  induction probes with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x = g x <;> simp [dist, h, ih, Nat.add_comm]

theorem unique_within_radius (code : I → List Bit) (e : ℕ)
    (sep : ∀ i j, i ≠ j → 2*e+1 ≤ dist (code i) (code j))
    (received : List Bit) (i j : I)
    (hi : (code i).length = received.length) (hj : (code j).length = received.length)
    (di : dist (code i) received ≤ e) (dj : dist (code j) received ≤ e) :
    i = j := by
  by_contra hne
  have hs := sep i j hne
  have ht := dist_triangle hi hj.symm
  rw [dist_symm received (code j)] at ht
  omega

variable [AddCommGroup V] [Module Bit V] [Fintype V] [Fintype I] [DecidableEq I]

theorem robust_linear_unique
    (forms : I → V →ₗ[Bit] Bit) (inj : Function.Injective forms) (k e : ℕ)
    (budget : ((Finset.univ : Finset (I × I)).filter fun t => t.1 ≠ t.2).card *
      binomialTail k (2*e+1) < 2^k) :
    ∃ probes : List V, probes.length = k ∧
      ∀ received : List Bit, received.length = k → ∀ i j : I,
        dist (probes.map (forms i)) received ≤ e →
        dist (probes.map (forms j)) received ≤ e → i = j := by
  obtain ⟨probes, hl, hm⟩ := robust_common_probes forms inj k e budget
  refine ⟨probes, hl, ?_⟩
  intro received hr i j hi hj
  apply unique_within_radius (fun a => probes.map (forms a)) e _ received i j _ _ hi hj
  · intro a b hab
    rw [dist_map]
    exact hm a b hab
  · simp [hl, hr]
  · simp [hl, hr]

#print axioms dist_triangle
#print axioms dist_map
#print axioms unique_within_radius
#print axioms robust_linear_unique

end UCFH.RobustLinear
