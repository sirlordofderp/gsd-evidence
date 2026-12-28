import Rows
namespace Resource
open Classical
variable {V : Type} (m : V → Nat) (R : V → List (List V))

def Live (x : V) := ∃ z, 0 < m z ∧ Path R z x
noncomputable def flag (x : V) := if Live m R x then 1 else 0

def Safe := ∀ x r, r ∈ R x → ∀ y ∈ r, Path R x y → weight (flag m R) r ≤ 1

theorem necessarySafe {g : V → Nat} (h : ∀ x, step m R g x ≤ g x) : Safe m R := by
  intro x r hr y hy back
  have less : ∀ z, flag m R z ≤ g z := by
    intro z
    unfold flag
    split
    · next H =>
      obtain ⟨u,hu,p⟩ := H
      exact Nat.le_trans hu (Nat.le_trans (bound m R h 0 u) (along m R h p))
    · exact Nat.zero_le _
  have diff (s : List V) (mem : y ∈ s) :
      weight (flag m R) s + g y ≤ weight g s + 1 := by
    induction s with
    | nil => simp at mem
    | cons z zs ih =>
      simp only [weight]
      rcases List.mem_cons.mp mem with e | he
      · subst z
        have := weight_mono less zs
        have : flag m R y ≤ 1 := by unfold flag; split <;> omega
        omega
      · specialize ih he
        have := less z
        omega
  have := diff r hy
  have := row_le m R h hr
  have := along m R h back
  omega

variable (vs : List V)
noncomputable def ancestors (x : V) := vs.filter (fun z => decide (Path R z x))
noncomputable def rank (x : V) := (ancestors R vs x).length

theorem ranks (allV : ∀ z, z ∈ vs) (nd : vs.Nodup) {x y : V} {r : List V}
    (hr : r ∈ R x) (hy : y ∈ r) :
    rank R vs y ≤ rank R vs x ∧ (¬Path R x y → rank R vs y < rank R vs x) := by
  have sub : ancestors R vs y ⊆ ancestors R vs x := by
    intro u hu
    obtain ⟨mem,h⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨mem,decide_eq_true (Path.next (of_decide_eq_true h) hr hy)⟩
  have nod : (ancestors R vs y).Nodup := nd.sublist List.filter_sublist
  refine ⟨nod.length_le_of_subset sub,?_⟩
  intro no
  have n : (x :: ancestors R vs y).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hx => no (of_decide_eq_true (List.mem_filter.mp hx).2),nod⟩
  have s : x :: ancestors R vs y ⊆ ancestors R vs x := by
    intro u hu
    rcases List.mem_cons.mp hu with e | h
    · subst u; exact List.mem_filter.mpr ⟨allV x,decide_eq_true (Path.refl _)⟩
    · exact sub h
  exact n.length_le_of_subset s

theorem weighted (g : V → Nat) (c : Nat) (r : List V)
    (h : ∀ y ∈ r, g y ≤ flag m R y * c) :
    weight g r ≤ weight (flag m R) r * c := by
  induction r with
  | nil => simp [weight]
  | cons y ys ih =>
    rw [weight,weight,Nat.add_mul]
    exact Nat.add_le_add (h y (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem sufficientSafe (allV : ∀ z, z ∈ vs) (nd : vs.Nodup)
    (M K : Nat) (mass : ∀ z, m z ≤ M) (width : ∀ z r, r ∈ R z → r.length ≤ K)
    (safe : Safe m R) : ∃ g, ∀ x, step m R g x ≤ g x := by
  let cap := fun n : Nat => M * (K+1)^n
  let g := fun x => flag m R x * cap (rank R vs x)
  have monoCap {i j : Nat} (h : i ≤ j) : cap i ≤ cap j :=
    Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) h)
  refine ⟨g,?_⟩
  intro x
  apply (best_le _ _ _ _).mpr
  constructor
  · by_cases pos : 0 < m x
    · have live : Live m R x := ⟨x,pos,Path.refl _⟩
      have le : M ≤ cap (rank R vs x) := by
        simpa [cap] using monoCap (Nat.zero_le (rank R vs x))
      simpa [g,flag,live] using Nat.le_trans (mass x) le
    · omega
  intro r hr
  by_cases live : Live m R x
  · have eq : g x = cap (rank R vs x) := by simp [g,flag,live]
    rw [eq]
    by_cases one : weight (flag m R) r ≤ 1
    · apply Nat.le_trans (weighted m R g (cap (rank R vs x)) r ?_)
      · simpa using Nat.mul_le_mul_right (cap (rank R vs x)) one
      · exact fun y hy => Nat.mul_le_mul_left _ (monoCap (ranks R vs allV nd hr hy).1)
    · have count : weight (flag m R) r ≤ r.length := by
        suffices ∀ s : List V, weight (flag m R) s ≤ s.length from this r
        intro s
        induction s with
        | nil => simp [weight]
        | cons z zs ih =>
          simp only [weight,List.length_cons]
          unfold flag at *
          split <;> omega
      have lt : ∀ y ∈ r, rank R vs y < rank R vs x :=
        fun y hy => (ranks R vs allV nd hr hy).2 (fun h => one (safe x r hr y hy h))
      have pos : 0 < rank R vs x := by
        cases r with
        | nil => simp [weight] at one
        | cons y ys => have := lt y (by simp); omega
      let d := rank R vs x - 1
      have e : d + 1 = rank R vs x := by unfold d; omega
      have h : ∀ y ∈ r, g y ≤ flag m R y * cap d := by
        intro y hy
        exact Nat.mul_le_mul_left _ (monoCap (by have := lt y hy; omega))
      apply Nat.le_trans (weighted m R g (cap d) r h)
      have w := Nat.le_trans count (width x r hr)
      apply Nat.le_trans (Nat.mul_le_mul_right (cap d) (Nat.le_succ_of_le w))
      rw [← e]
      simp only [cap,Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.le_refl]
  · have h : ∀ y ∈ r, g y ≤ flag m R y * 0 := by
      intro y hy
      have n : ¬Live m R y := by
        rintro ⟨z,hz,p⟩
        exact live ⟨z,hz,Path.next p hr hy⟩
      simp [g,flag,n]
    exact Nat.le_trans (weighted m R g 0 r h) (by simp)

theorem attained (f : Nat → Nat) (B : Nat) (h : ∀ t, f t ≤ B) :
    ∃ n, ∀ t, f t ≤ f n := by
  induction B with
  | zero => exact ⟨0,fun t => Nat.le_trans (h t) (Nat.zero_le _)⟩
  | succ B ih =>
    by_cases p : ∃ t, f t = B+1
    · obtain ⟨t,ht⟩ := p
      exact ⟨t,by rw [ht]; exact h⟩
    · exact ih fun t => by have := h t; have n : f t ≠ B+1 := fun e => p ⟨t,e⟩; omega

theorem stabilizes (allV : ∀ z, z ∈ vs) (g : V → Nat)
    (upper : ∀ x, step m R g x ≤ g x) :
    ∃ n, iter m R (n+1) = iter m R n := by
  have finite (l : List V) : ∃ n, ∀ y ∈ l, ∀ t, iter m R t y ≤ iter m R n y := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,hj⟩ := attained (fun t => iter m R t x) (g x) (fun t => bound m R upper t x)
      refine ⟨i+j,?_⟩
      intro y hy t
      rcases List.mem_cons.mp hy with e | h
      · subst y; exact Nat.le_trans (hj t) (later m R x (by omega))
      · exact Nat.le_trans (hi y h t) (later m R y (by omega))
  obtain ⟨n,h⟩ := finite vs
  exact ⟨n,funext fun x => Nat.le_antisymm (h x (allV x) (n+1)) (increasing m R n x)⟩

#print axioms stabilizes
#print axioms necessarySafe
#print axioms sufficientSafe
end Resource
