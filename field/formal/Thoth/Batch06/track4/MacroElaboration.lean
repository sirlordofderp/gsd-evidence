import Lean
namespace CSC06.Macro

/-- Sort-correct syntax: an atom can only appear at its declared endpoints. -/
inductive Expr {I : Type} (P : I → I → Type) : I → I → Type where
| atom {i j} : P i j → Expr P i j
| rev {i j} : Expr P i j → Expr P j i
| seq {i j k} : Expr P i j → Expr P j k → Expr P i k

variable {I : Type} {P Q R : I → I → Type} {D : I → Type}

def sub (s : ∀ {i j}, P i j → Expr Q i j) :
    ∀ {i j}, Expr P i j → Expr Q i j
  | _, _, .atom p => s p
  | _, _, .rev e => .rev (sub s e)
  | _, _, .seq a b => .seq (sub s a) (sub s b)

def sem (atoms : ∀ {i j}, P i j → D i → D j → Prop) :
    ∀ {i j}, Expr P i j → D i → D j → Prop
  | _, _, .atom p, x, y => atoms p x y
  | _, _, .rev a, x, y => sem atoms a y x
  | _, _, .seq a b, x, y => ∃ z, sem atoms a x z ∧ sem atoms b z y

theorem sem_sub (s : ∀ {i j}, P i j → Expr Q i j)
    (atoms : ∀ {i j}, Q i j → D i → D j → Prop) {i j} (e : Expr P i j)
    (x : D i) (y : D j) :
    sem (P := Q) (D := D) (@atoms) (sub (@s) e) x y ↔ sem (P := P) (D := D) (fun p => sem (P := Q) (D := D) (@atoms) (s p)) e x y := by
  induction e with
  | atom => rfl
  | rev _a ih => exact ih y x
  | seq a b ha hb =>
    change (∃ z, _ ∧ _) ↔ (∃ z, _ ∧ _)
    exact exists_congr (fun z => and_congr (ha x z) (hb z y))

theorem sub_comp (s : ∀ {i j}, P i j → Expr Q i j)
    (t : ∀ {i j}, Q i j → Expr R i j) {i j} (e : Expr P i j) :
    sub t (sub s e) = sub (fun p => sub t (s p)) e := by
  induction e <;> simp_all [sub]

theorem sub_identity {i j} (e : Expr P i j) : sub (fun p => Expr.atom p) e = e := by
  induction e <;> simp_all [sub]

def weighted (c : ∀ {i j}, P i j → Nat) : ∀ {i j}, Expr P i j → Nat
  | _, _, .atom p => c p
  | _, _, .rev a => 1 + weighted c a
  | _, _, .seq a b => 1 + weighted c a + weighted c b

/-- Raw expanded size charges shared uses repeatedly, unlike stored DAG nodes. -/
theorem charge_sub (s : ∀ {i j}, P i j → Expr Q i j)
    (c : ∀ {i j}, Q i j → Nat) {i j} (e : Expr P i j) :
    weighted c (sub s e) = weighted (fun p => weighted c (s p)) e := by
  induction e <;> simp_all [sub, weighted]

def square {i} (e : Expr P i i) : Nat → Expr P i i
  | 0 => e
  | n+1 => .seq (square e n) (square e n)

theorem square_raw_size {i} (p : P i i) (d : Nat) :
    weighted (fun _ => 1) (square (.atom p) d) + 1 = 2^(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (1 + weighted (fun _ => 1) (square (.atom p) d) + weighted (fun _ => 1) (square (.atom p) d)) + 1 = 2^((d+1)+1)
    rw [Nat.pow_succ 2 (d+1)]
    rw [← ih]; omega

/- Layer n+1 may only refer to level n. Earlier definitions may be carried
forward by an atom alias, so a topologically ordered finite library fits. -/
variable (V : Nat → I → I → Type)
abbrev Layers := ∀ n {i j}, V (n+1) i j → Expr (V n) i j

def expand (body : Layers V) :
    (n : Nat) → ∀ {i j}, Expr (V n) i j → Expr (V 0) i j
  | 0, _, _, e => e
  | n+1, _, _, e => expand body n (sub (body n) e)

def meanings (body : Layers V) (base : ∀ {i j}, V 0 i j → D i → D j → Prop) :
    (n : Nat) → ∀ {i j}, V n i j → D i → D j → Prop
  | 0, _, _, p => base p
  | n+1, _, _, p => sem (P := V n) (D := D) (meanings body (@base) n) (body n p)

theorem finite_library_conservative (body : Layers V)
    (base : ∀ {i j}, V 0 i j → D i → D j → Prop) (n : Nat)
    {i j} (e : Expr (V n) i j) (x : D i) (y : D j) :
    sem (P := V 0) (D := D) (@base) (expand V body n e) x y ↔
    sem (P := V n) (D := D) (meanings V body (@base) n) e x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sem (P := V 0) (D := D) (@base) (expand V body n (sub (body n) e)) x y ↔ _
    exact (ih (sub (body n) e)).trans (sem_sub (body n) (meanings V body (@base) n) e x y)

end CSC06.Macro
