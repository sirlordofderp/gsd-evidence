import Lean

namespace GSD.B02.GraphSandwich

abbrev Graph (S : Type) := S → S → Nat → Prop

inductive Path {S : Type} (g : Graph S) : S → S → Nat → Prop
  | idle (s) : Path g s s 0
  | snoc {s u v c w} : Path g s u c → g u v w → Path g s v (c+w)

-- Every edge is realizable with the same endpoints at no greater cost.
def Cheaper {S : Type} (fromG toG : Graph S) :=
  ∀ ⦃u v w⦄, fromG u v w → ∃ w', toG u v w' ∧ w' ≤ w

theorem lift_path {S : Type} {g h : Graph S} (incl : Cheaper g h)
  {s v c} (p : Path g s v c) : ∃ c', Path h s v c' ∧ c' ≤ c := by
  induction p with
  | idle => exact ⟨0, Path.idle s, Nat.le_refl _⟩
  | snoc _ he ih =>
    obtain ⟨b,pb,hb⟩ := ih
    obtain ⟨w',hw',hw⟩ := incl he
    exact ⟨b+w',Path.snoc pb hw',Nat.add_le_add hb hw⟩

theorem invariant_bound {S : Type} {g : Graph S} (R : S → Prop) (D : S → Nat)
  (edges : ∀ ⦃u v w⦄, R u → g u v w → R v ∧ D v ≤ D u + w)
  {s v c} (start : R s) (p : Path g s v c) : R v ∧ D v ≤ D s + c := by
  induction p with
  | idle => exact ⟨start,by omega⟩
  | snoc _ e ih =>
    obtain ⟨hu,du⟩ := ih
    obtain ⟨hv,dv⟩ := edges hu e
    exact ⟨hv,by omega⟩

def Reaches {S : Type} (g : Graph S) (s : S) (goal : S → Prop) (c : Nat) :=
  ∃ t, goal t ∧ Path g s t c

theorem safe_upper {S : Type} {safe actual : Graph S} (inc : Cheaper safe actual)
  {s goal U} (safePath : Reaches safe s goal U) :
  ∃ b, Reaches actual s goal b ∧ b ≤ U := by
  obtain ⟨t,ht,p⟩ := safePath
  obtain ⟨b,pb,hb⟩ := lift_path inc p
  exact ⟨b,⟨t,ht,pb⟩,hb⟩

theorem possible_lower {S : Type} {actual poss : Graph S} (inc : Cheaper actual poss)
  {s : S} {goal R : S → Prop} {D : S → Nat} {L : Nat}
  (start : R s) (zero : D s = 0)
  (edges : ∀ ⦃u v w⦄, R u → poss u v w → R v ∧ D v ≤ D u + w)
  (endpoints : ∀ t, R t → goal t → L ≤ D t)
  {c : Nat} (path : Reaches actual s goal c) : L ≤ c := by
  obtain ⟨t,ht,p⟩ := path
  obtain ⟨b,pb,hb⟩ := lift_path inc p
  have ⟨hr,hd⟩ := invariant_bound R D edges start pb
  have := endpoints t hr ht
  omega

theorem matched_bound_exact {S : Type} {g : Graph S} {s goal B}
  (upper : ∃ c, Reaches g s goal c ∧ c ≤ B)
  (lower : ∀ c, Reaches g s goal c → B ≤ c) :
  Reaches g s goal B ∧ ∀ c, Reaches g s goal c → B ≤ c := by
  obtain ⟨c,p,hc⟩ := upper
  have he := Nat.le_antisymm hc (lower c p)
  exact ⟨he ▸ p, lower⟩

theorem possible_cut_implies_no_path {S : Type} {actual poss : Graph S}
  (inc : Cheaper actual poss) {s : S} {goal R : S → Prop} (start : R s)
  (closed : ∀ ⦃u v w⦄, R u → poss u v w → R v)
  (separate : ∀ t, R t → ¬goal t) : ∀ c, ¬Reaches actual s goal c := by
  intro c h
  obtain ⟨t,ht,p⟩ := h
  obtain ⟨b,pb,_⟩ := lift_path inc p
  have I := invariant_bound R (fun _ => 0)
    (fun {_ _ _} hu he => ⟨closed hu he,Nat.zero_le _⟩) start pb
  exact separate t I.1 ht

-- Absence of a certified path in the inner graph does not imply infeasibility.
theorem missing_safe_edge : ∃ (safe actual : Graph Bool),
  Cheaper safe actual ∧ (∀ c, ¬Reaches safe false (· = true) c) ∧
  Reaches actual false (· = true) 1 := by
  let safe : Graph Bool := fun _ _ _ => False
  let actual : Graph Bool := fun u v w => u = false ∧ v = true ∧ w = 1
  have cut : ∀ c, ¬Reaches safe false (· = true) c :=
    possible_cut_implies_no_path (poss := safe) (R := fun t => t = false)
      (fun {_ _ _} he => False.elim he) rfl (fun {_ _ _} _ he => False.elim he)
      (fun t h => by subst t; decide)
  exact ⟨safe, actual, fun {_ _ _} he => False.elim he, cut, true, rfl,
    Path.snoc (w := 1) (Path.idle false) ⟨rfl,rfl,rfl⟩⟩

end GSD.B02.GraphSandwich
