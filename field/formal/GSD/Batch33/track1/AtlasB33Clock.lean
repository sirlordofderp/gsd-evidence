import Lean.Elab.Tactic.Omega

/-! Exact clock and reset label budgets. A lower bound is exhibited by an
injection from an explicitly sized finite alphabet into every implementation. -/
namespace GSD33.Clock

def iter {L : Type} (f : L → L) : Nat → L → L
  | 0, x => x
  | n+1, x => f (iter f n x)

def phase : Nat → Bool
  | 0 => false
  | n+1 => !(phase n)

theorem alternating_lower {L : Type} (f : L → L) (q : L) (out : L → Bool)
    {H : Nat} (hH : 1 ≤ H) (ok : ∀ t, t ≤ H → out (iter f t q) = phase t) :
    q ≠ f q := by
  intro eq
  have a := ok 0 (by omega)
  have b := ok 1 hH
  change out q = false at a
  change out (f q) = true at b
  rw [←eq, a] at b
  contradiction

theorem alternating_attain : ∀ t, iter Bool.not t false = phase t := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih => exact congrArg Bool.not ih

/-- The readout is supplied the parity bit, not the absolute time or a second state. -/
theorem external_phase_attain :
    ∃ (f : Unit → Unit) (out : Unit → Bool → Bool),
      ∀ t, out (iter f t ()) (phase t) = phase t :=
  ⟨id, fun _ supplied => supplied, fun _ => rfl⟩

structure Perm (L : Type) where
  f : L → L
  g : L → L
  fg : ∀ x, f (g x) = x
  gf : ∀ x, g (f x) = x

def resetAnswer (b : Bool) : Nat → Bool
  | 0 => b
  | _+1 => false

def Resets {L : Type} (H : Nat) (p : Perm L) (q : Bool → L) (out : L → Bool) :=
  ∀ b t, t ≤ H → out (iter p.f t (q b)) = resetAnswer b t

private theorem iter_add {L : Type} (f : L → L) (m n : Nat) (x : L) :
    iter f (n+m) x = iter f m (iter f n x) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg f ih

private theorem inner {L : Type} (f : L → L) (n : Nat) (x : L) :
    iter f n (f x) = f (iter f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem cancel {L : Type} (p : Perm L) (n : Nat) (x : L) :
    iter p.f n (iter p.g n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change p.f (iter p.f n (p.g (iter p.g n x))) = x
    rw [←inner p.f n (p.g (iter p.g n x)), p.fg, ih]

private theorem not_return {L : Type} (p : Perm L) (q : Bool → L) (out : L → Bool)
    {H t : Nat} (ok : Resets H p q out) (ht : 0 < t) (hH : t ≤ H) :
    iter p.f t (q true) ≠ q true := by
  intro eq
  have a := ok true 0 (by omega)
  change out (q true) = true at a
  have b := ok true t hH
  cases t with
  | zero => omega
  | succ t => rw [eq,a] at b; contradiction

/-- H+1 inverse iterates of the one-colored start are pairwise distinct.
The zero-colored start lies outside all of them. -/
theorem reset_lower {L : Type} (p : Perm L) (q : Bool → L) (out : L → Bool)
    {H : Nat} (ok : Resets H p q out) :
    ∃ e : Fin (H+2) → L, ∀ i j, e i = e j → i = j := by
  let e : Fin (H+2) → L := fun i =>
    if i.val = H+1 then q false else iter p.g i.val (q true)
  refine ⟨e, ?_⟩
  have disj (i : Nat) (hi : i ≤ H) : q false ≠ iter p.g i (q true) := by
    intro eq
    have h := congrArg (iter p.f i) eq
    rw [cancel] at h
    have a := ok true 0 (by omega)
    change out (q true) = true at a
    have b := ok false i hi
    rw [h,a] at b
    cases i <;> contradiction
  have distinct (i j : Nat) (hij : i < j) (hj : j ≤ H) :
      iter p.g i (q true) ≠ iter p.g j (q true) := by
    intro eq
    let d := j-i
    have dj : d+i=j := by dsimp [d]; omega
    have eq' : q true = iter p.g d (q true) := by
      rw [←dj, iter_add] at eq
      have h := congrArg (iter p.f i) eq
      simpa only [cancel] using h
    have h := congrArg (iter p.f d) eq'
    rw [cancel] at h
    exact not_return p q out ok (show 0<d by dsimp [d]; omega)
      (show d≤H by dsimp [d]; omega) h
  intro i j eq
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  by_cases a : i.val=H+1 <;> by_cases b : j.val=H+1
  · omega
  · exact False.elim (disj j.val (by omega) (by simpa [e,a,b] using eq))
  · exact False.elim (disj i.val (by omega) (by simpa [e,a,b] using eq.symm))
  · have w : iter p.g i.val (q true) = iter p.g j.val (q true) := by
      simpa [e,a,b] using eq
    by_cases lt : i.val < j.val
    · exact False.elim (distinct _ _ lt (by omega) w)
    · by_cases gt : j.val < i.val
      · exact False.elim (distinct _ _ gt (by omega) w.symm)
      · omega

def next (H : Nat) (x : Fin (H+2)) : Fin (H+2) :=
  if h : x.val+1 < H+2 then ⟨x.val+1,h⟩ else ⟨0,by omega⟩

def prev (H : Nat) (x : Fin (H+2)) : Fin (H+2) :=
  if x.val=0 then ⟨H+1,by omega⟩ else ⟨x.val-1,by have := x.isLt; omega⟩

def cycle (H : Nat) : Perm (Fin (H+2)) where
  f := next H
  g := prev H
  fg := by
    intro x
    apply Fin.ext
    have := x.isLt
    simp only [next,prev]
    split <;> rename_i h <;> simp only <;> split <;> simp_all <;> omega
  gf := by
    intro x
    apply Fin.ext
    have := x.isLt
    simp only [next,prev]
    split <;> rename_i h <;> simp only <;> split <;> simp_all <;> omega

def start (H : Nat) (b : Bool) : Fin (H+2) := if b then ⟨0,by omega⟩ else ⟨1,by omega⟩
def mark {H : Nat} (x : Fin (H+2)) : Bool := decide (x.val=0)

private theorem before_wrap (H : Nat) (x : Fin (H+2)) (t : Nat)
    (hw : x.val+t < H+2) : (iter (next H) t x).val = x.val+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have k := ih (by omega)
    change (next H (iter (next H) t x)).val = _
    simp only [next]
    split
    · simp only; omega
    · rename_i h; omega

theorem reset_attain (H : Nat) : Resets H (cycle H) (start H) mark := by
  intro b t ht
  have h : (iter (next H) t (start H b)).val = (start H b).val+t :=
    before_wrap _ _ _ (by cases b <;> simp [start] <;> omega)
  change decide ((iter (next H) t (start H b)).val = 0) = _
  rw [h]
  cases b <;> cases t <;> simp [start, resetAnswer] <;> omega

def drive {L : Type} (clock : Nat → Perm L) : Nat → L → L
  | 0,x => x
  | n+1,x => (clock n).f (drive clock n x)

def swap02 : Fin 3 → Fin 3 := fun x =>
  if x.val=0 then 2 else if x.val=2 then 0 else x

def clock : Nat → Perm (Fin 3)
  | 0 => ⟨swap02,swap02,by decide,by decide⟩
  | _+1 => ⟨id,id,fun _=>rfl,fun _=>rfl⟩

theorem scheduled_three_attain :
    ∀ b t, decide ((drive clock t (if b then 0 else 1)).val = 0) = resetAnswer b t := by
  intro b t
  induction t with
  | zero => cases b <;> rfl
  | succ t ih =>
    cases t with
    | zero => cases b <;> rfl
    | succ t => exact ih

end GSD33.Clock
