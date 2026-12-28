import Lean

/- T032: the crown graph, the full automorphism classification, and the
   obstruction to a stabilizing side flip for histories of unoriented edges.
   The history is a list of pairs (i,j) naming edges {L_i,R_j}. -/
namespace GSD21.CrownHistory

variable {I : Type}

def Bij {A B : Type} (f : A → B) : Prop :=
  (∀ ⦃x y⦄, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

def Adj (v w : Bool × I) : Prop := v.1 ≠ w.1 ∧ v.2 ≠ w.2

def Aut (f : Bool × I → Bool × I) : Prop :=
  Bij f ∧ ∀ v w, Adj (f v) (f w) ↔ Adj v w

def turn (e s : Bool) : Bool := if e then !s else s

def act (e : Bool) (p : I → I) (v : Bool × I) : Bool × I := (turn e v.1, p v.2)

private theorem turn_inj (e : Bool) {s t : Bool} (h : turn e s = turn e t) : s = t := by
  cases e <;> cases s <;> cases t <;> simp_all [turn]

private theorem turn_twice (e s : Bool) : turn e (turn e s) = s := by
  cases e <;> cases s <;> rfl

theorem action_is_aut (e : Bool) {p : I → I} (hp : Bij p) : Aut (act e p) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y h
    exact Prod.ext (turn_inj e (congrArg Prod.fst h)) (hp.1 (congrArg Prod.snd h))
  · intro y
    obtain ⟨x, hx⟩ := hp.2 y.2
    exact ⟨(turn e y.1,x), Prod.ext (turn_twice e _) hx⟩
  · intro v w
    constructor
    · intro h
      exact ⟨fun a => h.1 (congrArg (turn e) a), fun a => h.2 (congrArg p a)⟩
    · intro h
      exact ⟨fun a => h.1 (turn_inj e a), fun a => h.2 (hp.1 a)⟩

/-- The third-index hypothesis is precisely what the common-neighbor test needs.
    It holds for the n-index crown when n ≥ 3. -/
theorem common_neighbor_iff (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j) (v w : Bool × I) :
    (∃ z, Adj v z ∧ Adj w z) ↔ v.1 = w.1 := by
  constructor
  · rintro ⟨z,hv,hw⟩
    obtain ⟨sv,iv⟩ := v; obtain ⟨sw,iw⟩ := w; obtain ⟨sz,iz⟩ := z
    have hv' : sv ≠ sz := hv.1
    have hw' : sw ≠ sz := hw.1
    cases sv <;> cases sw <;> cases sz <;> simp_all
  · intro hs
    obtain ⟨k,hv,hw⟩ := third v.2 w.2
    have h : v.1 ≠ !v.1 := by cases v.1 <;> decide
    exact ⟨(!v.1,k),⟨h,Ne.symm hv⟩,⟨hs ▸ h,Ne.symm hw⟩⟩

theorem aut_classification (o : I) (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j)
    (f : Bool × I → Bool × I) : Aut f ↔ ∃ e p, Bij p ∧ f = act e p := by
  constructor
  · intro hf
    have same (s : Bool) (i : I) : (f (s,i)).1 = (f (s,o)).1 := by
      obtain ⟨z,hv,hw⟩ := (common_neighbor_iff third (s,i) (s,o)).2 rfl
      exact (common_neighbor_iff third _ _).1 ⟨f z,(hf.2 _ _).2 hv,(hf.2 _ _).2 hw⟩
    have diff : (f (false,o)).1 ≠ (f (true,o)).1 := by
      obtain ⟨k, hk, _⟩ := third o o
      have h := ((hf.2 (false,o) (true,k)).2 ⟨Bool.noConfusion, Ne.symm hk⟩).1
      rwa [same true k] at h
    have side (s : Bool) (i : I) : (f (s,i)).1 = turn (f (false,o)).1 s := by
      rw [same s i]
      cases s
      · cases (f (false,o)).1 <;> rfl
      · cases h : (f (false,o)).1 <;> cases k : (f (true,o)).1 <;> simp_all [turn]
    have idx (s : Bool) (i : I) : (f (s,i)).2 = (f (false,i)).2 := by
      cases s with
      | false => rfl
      | true =>
        apply Classical.byContradiction; intro h
        have neq : (f (true,i)).1 ≠ (f (false,i)).1 := by
          rw [same true i, same false i]; exact Ne.symm diff
        exact ((hf.2 (true,i) (false,i)).1 ⟨neq,h⟩).2 rfl
    let p : I → I := fun i => (f (false,i)).2
    have repr : f = act (f (false,o)).1 p := by
      funext v; obtain ⟨s,i⟩ := v
      exact Prod.ext (side s i) (idx s i)
    refine ⟨(f (false,o)).1,p,⟨?_,?_⟩,repr⟩
    · intro x y h
      have hxy : f (false,x) = f (false,y) :=
        Prod.ext ((same false x).trans (same false y).symm) h
      exact congrArg Prod.snd (hf.1.1 hxy)
    · intro y
      obtain ⟨⟨s,x⟩,hx⟩ := hf.1.2 (false,y)
      exact ⟨x,(idx s x).symm.trans (congrArg Prod.snd hx)⟩
  · rintro ⟨e,p,h,rfl⟩
    exact action_is_aut e h

def Inc (H : List (I × I)) (x y : I) : Prop := (x,y) ∈ H ∨ (y,x) ∈ H

def Matching (H : List (I × I)) : Prop :=
  ∀ x y z, Inc H x y → Inc H x z → y = z

def Flippable (H : List (I × I)) : Prop :=
  ∃ p : I → I, Bij p ∧ ∀ i j, (i,j) ∈ H → p i = j ∧ p j = i

private theorem inc_comm {H : List (I × I)} {x y : I} (h : Inc H x y) : Inc H y x :=
  h.elim Or.inr Or.inl

/-- A side flip sends {L_i,R_j} to {R_(p i),L_(p j)}. Thus preserving this
    particular unordered edge requires precisely p i = j and p j = i. -/
theorem flip_fixes_edge_iff (p : I → I) (i j : I) :
    ((act true p (false,i) = (false,i) ∧ act true p (true,j) = (true,j)) ∨
      (act true p (false,i) = (true,j) ∧ act true p (true,j) = (false,i))) ↔
      p i = j ∧ p j = i := by simp [act,turn]

/-- No finiteness, decidable equality, or choice of an ordering is assumed.
    Construct the involution by swapping every matched pair, fixing unused indices. -/
theorem flip_iff_matching (H : List (I × I)) : Flippable H ↔ Matching H := by
  constructor
  · rintro ⟨p,_,hp⟩ x y z hy hz
    have hv (a b : I) (h : Inc H a b) : p a = b := by
      rcases h with h|h
      · exact (hp _ _ h).1
      · exact (hp _ _ h).2
    exact (hv x y hy).symm.trans (hv x z hz)
  · intro hm
    letI := Classical.propDecidable
    let p : I → I := fun x => if h : ∃ y, Inc H x y then Classical.choose h else x
    have edge (x y : I) (h : Inc H x y) : p x = y := by
      have ex : ∃ z, Inc H x z := ⟨y,h⟩
      simp only [p,dif_pos ex]
      exact hm _ _ _ (Classical.choose_spec ex) h
    have invol (x : I) : p (p x) = x := by
      by_cases ex : ∃ y, Inc H x y
      · obtain ⟨y,h⟩ := ex
        rw [edge x y h,edge y x (inc_comm h)]
      · have fix : p x = x := by simp [p,ex]
        rw [fix,fix]
    refine ⟨p,⟨?_,fun y => ⟨p y,invol y⟩⟩,fun i j h => ?_⟩
    · intro x y eq; exact (invol x).symm.trans ((congrArg p eq).trans (invol y))
    · exact ⟨edge i j (Or.inl h),edge j i (Or.inr h)⟩

/-- A fresh time slot is prepended (reverse chronological storage). A conflict
    means a shared endpoint already had a *different* partner; repeats are safe. -/
theorem extend_iff (H : List (I × I)) (i j : I) (old : Flippable H) :
    Flippable ((i,j) :: H) ↔ (∀ y, Inc H i y → y = j) ∧ (∀ y, Inc H j y → y = i) := by
  have inc {x y : I} : Inc ((i,j)::H) x y ↔
      (x = i ∧ y = j) ∨ (x = j ∧ y = i) ∨ Inc H x y := by
    simp only [Inc,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro ((a|a)|(a|a))
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inl ⟨a.2,a.1⟩)
      · exact Or.inr (Or.inr (Or.inr a))
    · rintro (a|a|a)
      · exact Or.inl (Or.inl a)
      · exact Or.inr (Or.inl ⟨a.2,a.1⟩)
      · exact a.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
  rw [flip_iff_matching]
  constructor
  · intro hm
    exact ⟨fun y h => hm i y j (inc.2 (Or.inr (Or.inr h))) (inc.2 (Or.inl ⟨rfl,rfl⟩)),
      fun y h => hm j y i (inc.2 (Or.inr (Or.inr h))) (inc.2 (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
  · rintro ⟨hi,hj⟩ x y z hy hz
    have cases_i (z : I) (h : Inc ((i,j)::H) i z) : z = j := by
      rcases inc.1 h with a|a|a
      · exact a.2
      · exact a.2.trans a.1
      · exact hi _ a
    have cases_j (z : I) (h : Inc ((i,j)::H) j z) : z = i := by
      rcases inc.1 h with a|a|a
      · exact a.2.trans a.1
      · exact a.2
      · exact hj _ a
    rcases inc.1 hy with a|a|a
    · exact a.2.trans (cases_i _ (a.1 ▸ hz)).symm
    · exact a.2.trans (cases_j _ (a.1 ▸ hz)).symm
    · rcases inc.1 hz with b|b|b
      · exact (cases_i _ (b.1 ▸ hy)).trans b.2.symm
      · exact (cases_j _ (b.1 ▸ hy)).trans b.2.symm
      · exact ((flip_iff_matching H).1 old) _ _ _ a b

def FixesSlots (f : Bool × I → Bool × I) (H : List (I × I)) : Prop :=
  ∀ i j, (i,j) ∈ H →
    ((f (false,i) = (false,i) ∧ f (true,j) = (true,j)) ∨
     (f (false,i) = (true,j) ∧ f (true,j) = (false,i)))

theorem stabilized_flip_iff (o : I) (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j)
    (H : List (I × I)) :
    (∃ f, Aut f ∧ (f (false,o)).1 = true ∧ FixesSlots f H) ↔ Matching H := by
  rw [← flip_iff_matching]
  constructor
  · rintro ⟨f,hf,side,fix⟩
    obtain ⟨e,p,hp,rfl⟩ := (aut_classification o third f).1 hf
    cases e
    · contradiction
    · exact ⟨p,hp,fun i j h => (flip_fixes_edge_iff p i j).1 (fix i j h)⟩
  · rintro ⟨p,hp,swap⟩
    exact ⟨act true p,action_is_aut true hp,rfl, fun i j h => (flip_fixes_edge_iff p i j).2 (swap i j h)⟩

/-- Explicitly instantiate the side-flip criterion on the archived n-index crown. -/
theorem finite_crown_threshold (n : Nat) (hn : 3 ≤ n) (H : List (Fin n × Fin n)) :
    (∃ f, Aut f ∧ (f (false,(⟨0,by omega⟩ : Fin n))).1 = true ∧ FixesSlots f H) ↔ Matching H := by
  apply stabilized_flip_iff
  intro i j
  by_cases h0 : i.val = 0 ∨ j.val = 0
  · by_cases h1 : i.val = 1 ∨ j.val = 1
    · refine ⟨⟨2,by omega⟩,?_,?_⟩ <;> intro eq <;> have h := congrArg Fin.val eq <;> dsimp at h <;> omega
    · refine ⟨⟨1,by omega⟩,?_,?_⟩ <;> intro eq <;> have h := congrArg Fin.val eq <;> dsimp at h <;> omega
  · refine ⟨⟨0,by omega⟩,?_,?_⟩ <;> intro eq <;> have h := congrArg Fin.val eq <;> dsimp at h <;> omega

end GSD21.CrownHistory
