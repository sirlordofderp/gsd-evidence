import Init
namespace Resource
variable {V : Type}

def weight (f : V → Nat) : List V → Nat
  | [] => 0
  | i :: r => f i + weight f r

def best (m : Nat) (f : V → Nat) : List (List V) → Nat
  | [] => m
  | r :: rs => max (weight f r) (best m f rs)

theorem weight_mono {f g : V → Nat} (h : ∀ i, f i ≤ g i) (r : List V) :
    weight f r ≤ weight g r := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem best_le (m : Nat) (f : V → Nat) (rs : List (List V)) (n : Nat) :
    best m f rs ≤ n ↔ m ≤ n ∧ ∀ r ∈ rs, weight f r ≤ n := by
  induction rs with
  | nil => simp [best]
  | cons r rs ih => simp only [best, Nat.max_le, ih, List.forall_mem_cons]; exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

variable (m : V → Nat) (R : V → List (List V))
def step (f : V → Nat) (x : V) := best (m x) f (R x)
def iter : Nat → V → Nat
  | 0 => m
  | t+1 => step m R (iter t)

theorem mono {f g : V → Nat} (h : ∀ i, f i ≤ g i) (x : V) :
    step m R f x ≤ step m R g x := by
  have H := (best_le (m x) g (R x) _).mp (Nat.le_refl _)
  exact (best_le _ _ _ _).mpr ⟨H.1,fun r hr => Nat.le_trans (weight_mono h r) (H.2 r hr)⟩

theorem increasing (t : Nat) : ∀ x, iter m R t x ≤ iter m R (t+1) x := by
  induction t with
  | zero => intro x; exact ((best_le (m x) m (R x) _).mp (Nat.le_refl _)).1
  | succ t ih => exact mono m R ih

theorem bound {g : V → Nat} (h : ∀ x, step m R g x ≤ g x) (t : Nat) :
    ∀ x, iter m R t x ≤ g x := by
  induction t with
  | zero => intro x; exact ((best_le _ _ _ _).mp (h x)).1
  | succ t ih => exact fun x => Nat.le_trans (mono m R ih x) (h x)

theorem least {t : Nat} (stable : iter m R (t+1) = iter m R t) :
    step m R (iter m R t) = iter m R t ∧
    ∀ g, (∀ x, step m R g x ≤ g x) → ∀ x, iter m R t x ≤ g x :=
  ⟨stable, fun _ h => bound m R h t⟩

theorem row_le {g : V → Nat} (h : ∀ x, step m R g x ≤ g x)
    {x : V} {r : List V} (hr : r ∈ R x) : weight g r ≤ g x :=
  ((best_le _ _ _ _).mp (h x)).2 r hr

theorem member_le (g : V → Nat) {x : V} {r : List V} (h : x ∈ r) :
    g x ≤ weight g r := by
  induction r with
  | nil => simp at h
  | cons a r ih =>
    rw [weight]
    rcases List.mem_cons.mp h with e | he
    · subst a; omega
    · specialize ih he; omega

inductive Path : V → V → Prop where
  | refl (x) : Path x x
  | next {x y z r} : Path x y → r ∈ R z → y ∈ r → Path x z

theorem along {g : V → Nat} (h : ∀ x, step m R g x ≤ g x)
    {x y : V} (p : Path R x y) : g x ≤ g y := by
  induction p with
  | refl => exact Nat.le_refl _
  | next _ hr hy ih => exact Nat.le_trans ih (Nat.le_trans (member_le g hy) (row_le m R h hr))

-- Row split allows arbitrary order. The extra input must be active.
theorem obstruction {x y z : V} {a b c : List V}
    (hr : a ++ (y :: (b ++ (z :: c))) ∈ R x) (p : Path R x y)
    (t : Nat) (active : 0 < iter m R t z) :
    ¬ ∃ g, ∀ i, step m R g i ≤ g i := by
  rintro ⟨g,h⟩
  have app (u v : List V) : weight g (u ++ v) = weight g u + weight g v := by
    induction u with
    | nil => simp [weight]
    | cons i u ih => simp [weight, ih, Nat.add_assoc]
  have r := row_le m R h hr
  simp only [app,weight] at r
  have e := along m R h p
  have f := bound m R h t z
  omega

#print axioms increasing
#print axioms least
#print axioms obstruction
end Resource
namespace Resource
variable {V : Type} (m : V → Nat) (R : V → List (List V))

theorem propagate {x y : V} (p : Path R x y) :
    ∃ d, ∀ t, iter m R t x ≤ iter m R (t+d) y := by
  induction p with
  | refl => exact ⟨0,fun _ => Nat.le_refl _⟩
  | @next y z r _ hr hy ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨d+1,fun t => ?_⟩
    have H := ((best_le (m z) (iter m R (t+d)) (R z) _).mp (Nat.le_refl _)).2 r hr
    exact Nat.le_trans (h t) (Nat.le_trans (member_le _ hy) H)

theorem later (x : V) {t s : Nat} (h : t ≤ s) : iter m R t x ≤ iter m R s x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (increasing m R _ x)

theorem doubling {x y z : V} {a b c : List V}
    (hr : a ++ (y :: (b ++ (z :: c))) ∈ R x) (p : Path R x y) (q : Path R x z) :
    ∃ d : Nat, 0 < d ∧ ∀ t, 2 * iter m R t x ≤ iter m R (t+d) x := by
  obtain ⟨i,h⟩ := propagate m R p
  obtain ⟨j,k⟩ := propagate m R q
  refine ⟨i+j+1, by omega, fun t => ?_⟩
  let f := iter m R (t+(i+j))
  have hy : iter m R t x ≤ f y := Nat.le_trans (h t) (later m R y (by omega))
  have hz : iter m R t x ≤ f z := Nat.le_trans (k t) (later m R z (by omega))
  have H := ((best_le (m x) f (R x) _).mp (Nat.le_refl _)).2 _ hr
  have app (u v : List V) : weight f (u ++ v) = weight f u + weight f v := by
    induction u with
    | nil => simp [weight]
    | cons i u ih => simp [weight, ih, Nat.add_assoc]
  simp only [app, weight] at H
  change 2 * iter m R t x ≤ best (m x) f (R x)
  omega
#print axioms doubling
end Resource
