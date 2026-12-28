import Std

/- Histories are stored newest first. W is a type of possible worlds, D the
allowed observations and V their values. Nothing in W is a claim about cognition. -/
namespace UCFH.Memory

variable {W D V S : Type} (read : W → D → V)

def live (h : List (D × V)) (w : W) : Prop :=
  ∀ e ∈ h, read w e.1 = e.2

def consistent (h : List (D × V)) : Prop := ∃ w, live read h w

theorem live_cons (e : D × V) (h : List (D × V)) (w : W) :
    live read (e :: h) w ↔ read w e.1 = e.2 ∧ live read h w := by
  simp [live]

/-- A test of feasibility now and after one more report reconstructs all
surviving worlds, including when D is empty. Witnesses may differ across tests. -/
theorem reconstruct (h : List (D × V)) (w : W) :
    live read h w ↔ consistent read h ∧
      ∀ d, consistent read ((d, read w d) :: h) := by
  constructor
  · intro hw
    exact ⟨⟨w, hw⟩, fun d => ⟨w, (live_cons read _ _ _).2 ⟨rfl, hw⟩⟩⟩
  · rintro ⟨_, tests⟩ ⟨d,v⟩ he
    obtain ⟨u, hu⟩ := tests d
    obtain ⟨eq, agrees⟩ := (live_cons read _ _ _).1 hu
    exact eq.symm.trans (agrees (d,v) he)

structure Machine (D V S : Type) where
  start : S
  step : S → D × V → S
  accepts : S → Prop

def run (m : Machine D V S) : List (D × V) → S
  | [] => m.start
  | e :: h => m.step (run m h) e

def Exact (m : Machine D V S) : Prop :=
  ∀ h, m.accepts (run m h) ↔ consistent read h

def canonical : Machine D V (W → Prop) where
  start := fun _ => True
  step p e := fun w => read w e.1 = e.2 ∧ p w
  accepts p := ∃ w, p w

theorem canonical_run (h : List (D × V)) :
    run (canonical read) h = live read h := by
  induction h with
  | nil => funext w; simp [run, canonical, live]
  | cons e h ih =>
    rw [run, ih]
    funext w
    exact propext (live_cons read e h w).symm

theorem canonical_exact : Exact read (canonical read) := by
  intro h
  rw [canonical_run]
  rfl

variable (m : Machine D V S)
def decode (s : S) (w : W) : Prop :=
  m.accepts s ∧ ∀ d, m.accepts (m.step s (d, read w d))

/-- Every exact implementation determines the same survivor set. -/
theorem factor (ok : Exact read m) (h : List (D × V)) :
    decode read m (run m h) = live read h := by
  funext w
  apply propext
  rw [reconstruct]
  exact and_congr (ok h) (forall_congr' (fun d => ok ((d,read w d) :: h)))

theorem commutes (ok : Exact read m) (h : List (D × V)) (e : D × V) :
    decode read m (m.step (run m h) e) =
      (canonical read).step (decode read m (run m h)) e := by
  change decode read m (run m (e :: h)) = _
  rw [factor read m ok, factor read m ok, ← canonical_run, ← canonical_run]
  rfl

/-- Distinct survivor sets require distinct states in every exact machine. -/
theorem separation (ok : Exact read m) (h k : List (D × V))
    (diff : live read h ≠ live read k) : run m h ≠ run m k := by
  intro eq
  apply diff
  rw [← factor read m ok h, ← factor read m ok k, eq]

/-- A new type of question can be attached at readout without adding
persistent states. This is an extensional specification, not free computation. -/
theorem readout {A : Type} (ok : Exact read m) (h : List (D × V))
    (query : W → A) (a : A) :
    (∃ w, decode read m (run m h) w ∧ query w = a) ↔
    (∃ w, live read h w ∧ query w = a) := by
  rw [factor read m ok]

end UCFH.Memory
