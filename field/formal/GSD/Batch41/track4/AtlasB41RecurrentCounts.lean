import VisibleGrowth

/-! BRG-063 on an already stabilized visible update. Ancestor counts give a
finite ranking sufficient for the polynomial direction. Stabilization and
physical implementation are not modeled. The B25 doubling lemma is reused. -/
namespace GSD41.RecurrentCounts
open GSD25.VisibleGrowth

variable {A : Type} {n : Nat}

def Ranked (step : A → Fin n → Fin n) (level : Fin n → Nat) : Prop :=
  (∀ a x, level x ≤ level (step a x)) ∧
    ∀ a y x z, step a x = y → step a z = y →
      level x = level y → level z = level y → x = z

private theorem total_uniform_le {n : Nat} (w : Fin n → Nat) (b : Nat)
    (bound : ∀ i, w i ≤ b) : total n w ≤ n*b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change w 0 + total n (fun i => w i.succ) ≤ (n+1)*b
    rw [Nat.succ_mul, Nat.add_comm (n*b)]
    exact Nat.add_le_add (bound 0) (ih (fun i => w i.succ) (fun i => bound i.succ))

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  apply Nat.le_antisymm _ (Nat.zero_le _)
  have hh := total_uniform_le (fun _ : Fin n => 0) 0 (fun _ => Nat.zero_le _)
  simpa only [Nat.mul_zero] using hh

private theorem total_single_support {n : Nat} (w : Fin n → Nat) (b : Nat)
    (bound : ∀ i, w i ≤ b) (nonzero : ∀ i j, 0 < w i → 0 < w j → i = j) :
    total n w ≤ b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases h : w 0 = 0
    · have r := ih (fun i => w i.succ) (fun i => bound i.succ)
        (fun i j hi hj => Fin.succ_inj.mp (nonzero i.succ j.succ hi hj))
      simpa only [total, h, Nat.zero_add] using r
    · have z (i : Fin n) : w i.succ = 0 := Nat.eq_zero_of_not_pos
        (fun hi => Fin.succ_ne_zero i (nonzero 0 i.succ (Nat.pos_of_ne_zero h) hi).symm)
      change w 0 + total n (fun i => w i.succ) ≤ b
      rw [show (fun i : Fin n => w i.succ) = fun _ => 0 from funext z, total_zero, Nat.add_zero]
      exact bound 0

private theorem total_add {n : Nat} (p q : Fin n → Nat) :
    total n (fun i => p i + q i) = total n p + total n q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; ac_rfl

def envelope (n h level : Nat) : Nat := ((n+1)*(h+1))^level

private theorem envelope_time (n h k : Nat) : envelope n h k ≤ envelope n (h+1) k :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left (n+1) (by omega)) k

private theorem envelope_level (n h : Nat) {k l : Nat} (hkl : k ≤ l) :
    envelope n h k ≤ envelope n h l :=
  Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hkl

private theorem envelope_absorbs_lower (n h k : Nat) :
    envelope n h (k+1) + n * envelope n h k ≤ envelope n (h+1) (k+1) := by
  let a := (n+1)*(h+1)
  let b := (n+1)*(h+1+1)
  have eq : b = a+(n+1) := by dsimp [a,b]; rw [Nat.mul_succ]
  have hab : a ≤ b := by omega
  have hb : a+n ≤ b := by omega
  change a^(k+1) + n*a^k ≤ b^(k+1)
  rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm n (a^k), ← Nat.mul_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hab k) hb

private def sameLevel (step : A → Fin n → Fin n) (level w : Fin n → Nat) (a : A) (y x : Fin n) :=
  if step a x = y ∧ level x = level y then w x else 0

private def lowerLevel (step : A → Fin n → Fin n) (level w : Fin n → Nat) (a : A) (y x : Fin n) :=
  if step a x = y ∧ level x < level y then w x else 0

private theorem row_split (step : A → Fin n → Fin n) (level w : Fin n → Nat)
    (ranked : Ranked step level) (a : A) (y : Fin n) :
    row (step a) w y = total n (sameLevel step level w a y) +
      total n (lowerLevel step level w a y) := by
  rw [row, ← total_add]
  congr 1
  funext x
  by_cases hit : step a x = y
  · by_cases same : level x = level y
    · simp [hit, same, sameLevel, lowerLevel]
    · have lo : level x < level y := Nat.lt_of_le_of_ne (hit ▸ ranked.1 a x) same
      simp [hit, same, lo, sameLevel, lowerLevel]
  · simp [hit, sameLevel, lowerLevel]

private theorem row_upper (step : A → Fin n → Fin n) (level w : Fin n → Nat)
    (ranked : Ranked step level) (h : Nat) (bound : ∀ x, w x ≤ envelope n h (level x))
    (a : A) (y : Fin n) : row (step a) w y ≤ envelope n (h+1) (level y) := by
  rw [row_split step level w ranked a y]
  have s : total n (sameLevel step level w a y) ≤ envelope n h (level y) := by
    apply total_single_support
    · intro i; unfold sameLevel; split
      · rename_i eq
        exact eq.2 ▸ bound i
      · exact Nat.zero_le _
    · intro i j hi hj
      have hi' : step a i = y ∧ level i = level y := by
        by_cases e : step a i = y ∧ level i = level y
        · exact e
        · simp [sameLevel, e] at hi
      have hj' : step a j = y ∧ level j = level y := by
        by_cases e : step a j = y ∧ level j = level y
        · exact e
        · simp [sameLevel, e] at hj
      exact ranked.2 a y i j hi'.1 hj'.1 hi'.2 hj'.2
  cases e : level y with
  | zero =>
    have lo : lowerLevel step level w a y = fun _ => 0 :=
      funext fun x => by
        unfold lowerLevel
        split
        · rename_i test
          exact False.elim (Nat.not_lt_zero _ (e ▸ test.2))
        · rfl
    rw [lo, total_zero, Nat.add_zero]
    simp only [e] at s ⊢
    exact Nat.le_trans s (envelope_time n h 0)
  | succ k =>
    have lo : total n (lowerLevel step level w a y) ≤ n * envelope n h k := by
      apply total_uniform_le
      intro i
      unfold lowerLevel
      split
      · rename_i eq
        have lt : level i < k+1 := by rw [← e]; exact eq.2
        exact Nat.le_trans (bound i) (envelope_level n h (Nat.le_of_lt_succ lt))
      · exact Nat.zero_le _
    simp only [e] at s ⊢
    exact Nat.le_trans (Nat.add_le_add s lo) (envelope_absorbs_lower n h k)

/-- Bound every count when edges do not descend in supplied level and each
same-letter row has at most one same-level incoming state. -/
theorem polynomial_coordinate (step : A → Fin n → Fin n)
    (c : Nat → Fin n → Nat) (hc : Evolution step c) (level : Fin n → Nat)
    (ranked : Ranked step level) (h : Nat) (x : Fin n) :
    c h x ≤ envelope n h (level x) := by
  induction h generalizing x with
  | zero =>
    rw [hc.1 x]
    exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  | succ h ih =>
    rcases (hc.2 h).2.2 x with keep | ⟨a,enter⟩
    · rw [keep]; exact Nat.le_trans (ih x) (envelope_time n h (level x))
    · rw [enter]; exact row_upper step level (c h) ranked h ih a x

/-- Taking any supplied upper bound r on levels yields a total bound of
n * ((n+1)*(h+1))^r. This need not be the optimal per-component degree. -/
theorem polynomial_total (step : A → Fin n → Fin n)
    (c : Nat → Fin n → Nat) (hc : Evolution step c) (level : Fin n → Nat)
    (ranked : Ranked step level) (r : Nat) (top : ∀ x, level x ≤ r) (h : Nat) :
    total n (c h) ≤ n * envelope n h r :=
  total_uniform_le (c h) _ (fun x =>
    Nat.le_trans (polynomial_coordinate step c hc level ranked h x) (envelope_level n h (top x)))

private theorem total_mono {n : Nat} (p q : Fin n → Nat) (h : ∀ i, p i ≤ q i) :
    total n p ≤ total n q := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (h 0) (ih (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ))

private theorem total_strict {n : Nat} (p q : Fin n → Nat) (h : ∀ i, p i ≤ q i)
    (j : Fin n) (hj : p j < q j) : total n p < total n q := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k,rfl⟩
    · exact Nat.add_lt_add_of_lt_of_le hj
        (total_mono (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ))
    · exact Nat.add_lt_add_of_le_of_lt (h 0)
        (ih (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ) k hj)

def linked (step : A → Fin n → Fin n) (x y : Fin n) : Prop :=
  ∃ w, follow step x w = y

private theorem follow_append (step : A → Fin n → Fin n) (x : Fin n) (u v : List A) :
    follow step x (u++v) = follow step (follow step x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (step a x)

private theorem linked_trans (step : A → Fin n → Fin n) {x y z : Fin n}
    (hxy : linked step x y) (hyz : linked step y z) : linked step x z := by
  obtain ⟨u,hu⟩ := hxy
  obtain ⟨v,hv⟩ := hyz
  exact ⟨u++v,by rw [follow_append, hu, hv]⟩

def RecurrentCollision (step : A → Fin n → Fin n) : Prop :=
  ∃ a x z y, x ≠ z ∧ step a x = y ∧ step a z = y ∧
    linked step y x ∧ linked step y z

noncomputable def ancestorBit (step : A → Fin n → Fin n) (y i : Fin n) : Nat :=
  @ite Nat (linked step i y) (Classical.propDecidable _) 1 0

noncomputable def ancestorLevel (step : A → Fin n → Fin n) (y : Fin n) : Nat :=
  total n (ancestorBit step y)

private theorem ancestor_mono (step : A → Fin n → Fin n) {x y : Fin n}
    (hxy : linked step x y) (i : Fin n) : ancestorBit step x i ≤ ancestorBit step y i := by
  by_cases h : linked step i x
  · simp [ancestorBit, h, linked_trans step h hxy]
  · simp [ancestorBit, h]

private theorem ancestor_strict (step : A → Fin n → Fin n) {x y : Fin n}
    (reach : linked step x y) (noReturn : ¬ linked step y x) :
    ancestorLevel step x < ancestorLevel step y := by
  apply total_strict _ _ (ancestor_mono step reach) y
  have self : linked step y y := ⟨[],rfl⟩
  simp [ancestorBit, noReturn, self]

private theorem return_of_same_level (step : A → Fin n → Fin n) {x y : Fin n}
    (reach : linked step x y) (eq : ancestorLevel step x = ancestorLevel step y) :
    linked step y x := by
  by_cases h : linked step y x
  · exact h
  · have lt := ancestor_strict step reach h
    rw [eq] at lt
    exact False.elim (Nat.lt_irrefl _ lt)

/-- Count the set of vertices with a directed path to each target. This count
is nondecreasing on edges, and strictly increasing on any nonreturning edge. -/
theorem ancestor_ranks (step : A → Fin n → Fin n) (absent : ¬ RecurrentCollision step) :
    Ranked step (ancestorLevel step) := by
  refine ⟨fun a x => total_mono _ _ (ancestor_mono step ⟨[a],rfl⟩), ?_⟩
  intro a y x z hx hz lx lz
  by_cases e : x = z
  · exact e
  · have ex : linked step x y := ⟨[a],hx⟩
    have ez : linked step z y := ⟨[a],hz⟩
    exact False.elim (absent ⟨a,x,z,y,e,hx,hz,
      return_of_same_level step ex lx, return_of_same_level step ez lz⟩)

/-- No same-letter recurrent collision gives a polynomial total capacity
bound on the supplied visible recurrence, without any rank oracle. -/
theorem no_collision_polynomial (step : A → Fin n → Fin n) (c : Nat → Fin n → Nat)
    (hc : Evolution step c) (absent : ¬ RecurrentCollision step) (h : Nat) :
    total n (c h) ≤ n * envelope n h n := by
  apply polynomial_total step c hc (ancestorLevel step) (ancestor_ranks step absent) n
  · intro x
    have ht := total_uniform_le (ancestorBit step x) 1 (fun i => by unfold ancestorBit; split <;> omega)
    simpa only [ancestorLevel, Nat.mul_one] using ht

/-- Actual return words certify same-component membership; their maximum
length plus one is a fixed block with an explicitly iterated lower bound. -/
theorem collision_exponential (step : A → Fin n → Fin n) (c : Nat → Fin n → Nat)
    (hc : Evolution step c) (hit : RecurrentCollision step) :
    ∃ y : Fin n, ∃ K : Nat, 0 < K ∧ ∀ j : Nat, 2^j ≤ c (j*K) y := by
  obtain ⟨a,x,z,y,ne,hx,hz,⟨p,hp⟩,⟨q,hq⟩⟩ := hit
  let L := max p.length q.length
  refine ⟨y,L+1,by omega,?_⟩
  intro j
  exact recurrent_collision_iteration hc ne a hx hz p q hp hq L
    (Nat.le_max_left ..) (Nat.le_max_right ..) j

end GSD41.RecurrentCounts
