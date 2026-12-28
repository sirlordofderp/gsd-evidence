import Init.Data.List.Lemmas
import Init.Data.Nat.Dvd
import Init.Omega

namespace CSC26.ZeroBlockObserver

abbrev Word := List Bool
abbrev zeros (n : Nat) : Word := List.replicate n false

/-- Concatenations of n copies of the unique block of k zero letters. -/
def Language (k : Nat) (w : Word) : Prop := ∃ n, w = zeros (k*n)

/-- Explicit concatenation of copies of a fixed word. -/
def repeatBlock (u : Word) : Nat → Word
  | 0 => []
  | n+1 => u ++ repeatBlock u n

private theorem join_zeros (i j : Nat) : zeros i ++ zeros j = zeros (i+j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    change false :: (zeros i ++ zeros j) = _
    rw [ih, Nat.succ_add]
    rfl

theorem literal_generator_semantics (k : Nat) (w : Word) :
    Language k w ↔ ∃ n, w = repeatBlock (zeros k) n := by
  have law (n : Nat) : repeatBlock (zeros k) n = zeros (k*n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [repeatBlock,ih,join_zeros,Nat.mul_succ,Nat.add_comm]
  simp only [law,Language]

def run {σ : Type} (δ : σ → Bool → σ) : σ → Word → σ
  | s, [] => s
  | s, b::w => run δ (δ s b) w

abbrev space (k : Nat) := Option (Fin k)
def residue (hk : 0 < k) (n : Nat) : Fin k := ⟨n % k, Nat.mod_lt _ hk⟩
def start (hk : 0 < k) : space k := some ⟨0,hk⟩
def step (hk : 0 < k) : space k → Bool → space k
  | some i, false => some (residue hk (i.val+1))
  | _, _ => none

private theorem run_append {σ : Type} (δ : σ → Bool → σ) (s : σ) (u v : Word) :
    run δ s (u++v) = run δ (run δ s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a _ ih => exact ih (δ s a)

private theorem sink (hk : 0 < k) (w : Word) : run (step hk) none w = none := by
  induction w with
  | nil => rfl
  | cons b _ ih => cases b <;> exact ih

private theorem run_zeros (hk : 0 < k) (i : Fin k) (n : Nat) :
    run (step hk) (some i) (zeros n) = some (residue hk (i.val+n)) := by
  induction n generalizing i with
  | zero =>
    apply congrArg some
    apply Fin.ext
    exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ n ih =>
    change run (step hk) (some (residue hk (i.val+1))) (zeros n) = _
    rw [ih]
    apply congrArg some
    apply Fin.ext
    change (((i.val + 1) % k) + n) % k = (i.val + (n+1)) % k
    rw [Nat.mod_add_mod]
    congr 1
    omega

private theorem only_zeros (hk : 0 < k) (w : Word) (i j : Fin k)
    (hit : run (step hk) (some i) w = some j) : ∃ n, w = zeros n := by
  induction w generalizing i with
  | nil => exact ⟨0,rfl⟩
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨n,rfl⟩ := ih _ hit
      exact ⟨n+1,rfl⟩
    | true =>
      change run (step hk) none w = some j at hit
      rw [sink] at hit
      contradiction

theorem recognizes (hk : 0 < k) (w : Word) :
    run (step hk) (start hk) w = start hk ↔ Language k w := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := only_zeros hk w _ _ h
    unfold start at h
    rw [run_zeros] at h
    have r := congrArg Fin.val (Option.some.inj h)
    change (0+n) % k = 0 at r
    rw [Nat.zero_add] at r
    obtain ⟨d,hd⟩ := (Nat.dvd_iff_mod_eq_zero k n).2 r
    exact ⟨d,by rw [hd]⟩
  · rintro ⟨n,rfl⟩
    unfold start
    rw [run_zeros]
    apply congrArg some
    apply Fin.ext
    change (0 + k*n) % k = 0
    simp

def accessWord : space k → Word
  | none => [true]
  | some i => zeros i.val

theorem all_reachable (hk : 0 < k) (s : space k) :
    run (step hk) (start hk) (accessWord s) = s := by
  cases s with
  | none => rfl
  | some i =>
    unfold accessWord start
    rw [run_zeros]
    apply congrArg some
    apply Fin.ext
    change (0 + i.val) % k = i.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]

private theorem completes (hk : 0 < k) (j : Fin k) :
    run (step hk) (some j) (zeros (k-j.val)) = start hk := by
  rw [run_zeros]
  apply congrArg some
  apply Fin.ext
  change (j.val + (k-j.val)) % k = 0
  have h := j.isLt
  rw [show j.val + (k-j.val) = k by omega, Nat.mod_self]

private theorem earlier (hk : 0 < k) {i j : Fin k} (lt : i.val < j.val) :
    run (step hk) (some i) (zeros (k-j.val)) ≠ start hk := by
  rw [run_zeros]
  intro h
  have r := congrArg Fin.val (Option.some.inj h)
  change (i.val + (k-j.val)) % k = 0 at r
  have h := j.isLt
  rw [Nat.mod_eq_of_lt (by omega)] at r
  omega

/-- Equal answers under every suffix imply equality of the sink/residue states. -/
theorem separated (hk : 0 < k) (s t : space k)
    (eqv : ∀ z, run (step hk) s z = start hk ↔ run (step hk) t z = start hk) : s=t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some j =>
      have h := (eqv _).2 (completes hk j)
      rw [sink] at h
      contradiction
  | some i =>
    cases t with
    | none =>
      have h := (eqv _).1 (completes hk i)
      rw [sink] at h
      contradiction
    | some j =>
      rcases Nat.lt_trichotomy i.val j.val with l | e | g
      · exact False.elim (earlier hk l ((eqv _).2 (completes hk j)))
      · exact congrArg some (Fin.ext e)
      · exact False.elim (earlier hk g ((eqv _).1 (completes hk i)))

/-- The k residues and the dead state inject into every deterministic exact
    recognizer by running their displayed access words from its own reset. -/
theorem every_exact_machine_separates (hk : 0 < k) {σ : Type}
    (δ : σ → Bool → σ) (s₀ : σ) (accept : σ → Prop)
    (exactness : ∀ w, accept (run δ s₀ w) ↔ Language k w) (p q : space k)
    (h : run δ s₀ (accessWord p) = run δ s₀ (accessWord q)) : p=q := by
  apply separated hk
  intro z
  have eqv : accept (run δ s₀ (accessWord p ++ z)) ↔ accept (run δ s₀ (accessWord q ++ z)) := by
    rw [run_append, run_append, h]
  rw [exactness, exactness, ←recognizes hk, ←recognizes hk, run_append, run_append,
      all_reachable, all_reachable] at eqv
  exact eqv

end CSC26.ZeroBlockObserver
