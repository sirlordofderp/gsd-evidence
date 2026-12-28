import Lean

/- Canonical T013, fully visible recurrence. "Largest" is expressed by
   inequalities and membership among the idle / command values. No result
   here identifies this recurrence with a physical/reversible optimum. -/
namespace GSD25.VisibleGrowth

def total : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, w => w 0 + total n (fun i => w i.succ)

def row {n : Nat} (f : Fin n → Fin n) (w : Fin n → Nat) (x : Fin n) :=
  total n (fun y => if f y = x then w y else 0)

def Stage {n : Nat} {A : Type} (step : A → Fin n → Fin n) (w v : Fin n → Nat) : Prop :=
  (∀ x, w x ≤ v x) ∧ (∀ a x, row (step a) w x ≤ v x) ∧
  (∀ x, v x = w x ∨ ∃ a, v x = row (step a) w x)

def Evolution {n : Nat} {A : Type} (step : A → Fin n → Fin n)
    (c : Nat → Fin n → Nat) : Prop :=
  (∀ x, c 0 x = 1) ∧ ∀ h, Stage step (c h) (c (h+1))

private theorem total_mono {n : Nat} {u v : Fin n → Nat} (h : ∀ i, u i ≤ v i) :
    total n u ≤ total n v := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

private theorem total_constant (n k : Nat) : total n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Nat.succ_mul, Nat.add_comm]

private theorem total_at_least {n : Nat} (w : Fin n → Nat) (i : Fin n) :
    w i ≤ total n w := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain eq | ⟨j,eq⟩ := Fin.eq_zero_or_eq_succ i
    · subst i; exact Nat.le_add_right ..
    · subst i
      exact Nat.le_trans (ih (fun u => w u.succ) j) (Nat.le_add_left ..)

private theorem total_at_least_two {n : Nat} (w : Fin n → Nat) (i j : Fin n) (hne : i ≠ j) :
    w i + w j ≤ total n w := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ei | ⟨u,ei⟩ := Fin.eq_zero_or_eq_succ i <;> subst i
    · obtain ej | ⟨v,ej⟩ := Fin.eq_zero_or_eq_succ j <;> subst j
      · exact False.elim (hne rfl)
      · exact Nat.add_le_add_left (total_at_least (fun k : Fin n => w k.succ) v) _
    · obtain ej | ⟨v,ej⟩ := Fin.eq_zero_or_eq_succ j <;> subst j
      · rw [Nat.add_comm]
        exact Nat.add_le_add_left (total_at_least (fun k : Fin n => w k.succ) u) _
      · exact Nat.le_trans (ih (fun k => w k.succ) u v (fun e => hne (congrArg Fin.succ e))) (Nat.le_add_left ..)

private theorem row_le_total {n : Nat} (f : Fin n → Fin n) (w : Fin n → Nat) (x : Fin n) :
    row f w x ≤ total n w := by
  apply total_mono
  intro i; split <;> simp

private theorem row_at_least {n : Nat} (f : Fin n → Fin n) (w : Fin n → Nat) (x : Fin n) :
    w x ≤ row f w (f x) := by
  simpa using total_at_least (fun i => if f i = f x then w i else 0) x

theorem growth_per_round {n : Nat} {A : Type} {step : A → Fin n → Fin n} {w v : Fin n → Nat}
    (hs : Stage step w v) : total n v ≤ n * total n w := by
  rw [← total_constant]
  apply total_mono
  intro x
  cases hs.2.2 x with
  | inl e => rw [e]; exact total_at_least w x
  | inr h => obtain ⟨a,e⟩ := h; rw [e]; exact row_le_total (step a) w x

theorem constant_row {n : Nat} {A : Type} {step : A → Fin n → Fin n} {w v : Fin n → Nat}
    (hs : Stage step w v) (every : ∀ x, ∃ a, ∀ i, step a i = x) :
    ∀ x, v x = total n w := by
  intro x
  have ub : v x ≤ total n w := by
    cases hs.2.2 x with
    | inl e => rw [e]; exact total_at_least w x
    | inr h => obtain ⟨a,e⟩ := h; rw [e]; exact row_le_total (step a) w x
  obtain ⟨a,ha⟩ := every x
  have lb := hs.2.1 a x
  simpa [row, ha] using Nat.le_antisymm ub (by simpa [row, ha] using lb)

theorem constant_commands_total {n : Nat} {A : Type} {step : A → Fin n → Fin n}
    {c : Nat → Fin n → Nat} (hc : Evolution step c) (every : ∀ x, ∃ a, ∀ i, step a i = x) :
    ∀ h, total n (c h) = n^(h+1) := by
  intro h
  induction h with
  | zero =>
    have equ : c 0 = fun _ => 1 := funext hc.1
    rw [equ, total_constant]; simp
  | succ h ih =>
    have equ : c (h+1) = fun _ => total n (c h) := funext (constant_row (hc.2 h) every)
    rw [equ, total_constant, ih, Nat.mul_comm n, Nat.pow_succ n (h+1)]

/-- Taking one available constant command for each target realizes exactly
    the preceding evolution, rather than merely constraining a possible one. -/
theorem constant_commands_attain (n : Nat) :
    Evolution (fun (a : Fin n) (_ : Fin n) => a) (fun h _ => n^h) := by
  refine ⟨fun _ => rfl, fun h => ⟨?_,?_,?_⟩⟩
  · intro x
    change n^h ≤ n^(h+1)
    rw [Nat.pow_succ, Nat.mul_comm, ← total_constant n (n^h)]
    exact total_at_least (fun _ => n^h) x
  · intro a x
    exact Nat.le_trans (row_le_total (fun _ => a) (fun _ => n^h) x)
      (by change total n (fun _ => n^h) ≤ n^(h+1); rw [total_constant, Nat.pow_succ, Nat.mul_comm n (n^h)]; exact Nat.le_refl _)
  · intro x
    right; refine ⟨x,?_⟩
    simp [row,total_constant,Nat.pow_succ,Nat.mul_comm]

def follow {n : Nat} {A : Type} (step : A → Fin n → Fin n) (x : Fin n) : List A → Fin n
  | [] => x
  | a::as => follow step (step a x) as

theorem word_transport {n : Nat} {A : Type} {step : A → Fin n → Fin n}
    {c : Nat → Fin n → Nat} (hc : Evolution step c) (w : List A) (x : Fin n) (h : Nat) :
    c h x ≤ c (h+w.length) (follow step x w) := by
  induction w generalizing x h with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    have first : c h x ≤ c (h+1) (step a x) :=
      Nat.le_trans (row_at_least (step a) (c h) x) ((hc.2 h).2.1 a (step a x))
    simpa [follow, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Nat.le_trans first (ih (step a x) (h+1))

private theorem idle_transport {n : Nat} {A : Type} {step : A → Fin n → Fin n}
    {c : Nat → Fin n → Nat} (hc : Evolution step c) {h k : Nat} (hk : h ≤ k) (x : Fin n) :
    c h x ≤ c k x := by
  induction hk with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih ((hc.2 _).1 x)

/-- Two distinct predecessors of y with bounded return paths from y force
    a doubling over one aligned block. The path-length bound is supplied. -/
theorem recurrent_collision_doubles {n : Nat} {A : Type} {step : A → Fin n → Fin n}
    {c : Nat → Fin n → Nat} (hc : Evolution step c) {u v y : Fin n} (different : u ≠ v)
    (merge : A) (hu : step merge u = y) (hv : step merge v = y)
    (p q : List A) (ep : follow step y p = u) (eq : follow step y q = v)
    (L : Nat) (lp : p.length ≤ L) (lq : q.length ≤ L) (h : Nat) :
    2 * c h y ≤ c (h+L+1) y := by
  have U := word_transport hc p y h
  have V := word_transport hc q y h
  rw [ep] at U; rw [eq] at V
  have U' := Nat.le_trans U (idle_transport hc (Nat.add_le_add_left lp h) u)
  have V' := Nat.le_trans V (idle_transport hc (Nat.add_le_add_left lq h) v)
  have both := total_at_least_two (fun i => if step merge i = y then c (h+L) i else 0) u v different
  simp only [hu, hv, if_true] at both
  have bound := Nat.le_trans (Nat.add_le_add U' V') (Nat.le_trans both ((hc.2 (h+L)).2.1 merge y))
  simpa [Nat.two_mul] using bound

theorem recurrent_collision_iteration {n : Nat} {A : Type} {step : A → Fin n → Fin n}
    {c : Nat → Fin n → Nat} (hc : Evolution step c) {u v y : Fin n} (different : u ≠ v)
    (merge : A) (hu : step merge u = y) (hv : step merge v = y)
    (p q : List A) (ep : follow step y p = u) (eq : follow step y q = v)
    (L : Nat) (lp : p.length ≤ L) (lq : q.length ≤ L) (k : Nat) :
    2^k ≤ c (k*(L+1)) y := by
  induction k with
  | zero => simp [hc.1]
  | succ k ih =>
    have dbl := recurrent_collision_doubles hc different merge hu hv p q ep eq L lp lq (k*(L+1))
    rw [Nat.pow_succ, Nat.succ_mul, ← Nat.add_assoc, Nat.mul_comm (2^k)]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) dbl

end GSD25.VisibleGrowth
