import Lean

/- Weighted half of canonical T025. x is a state-pair; a test may terminate
   precisely when it separates that pair. We charge the cost of every action
   and the terminating test. Only complete finite plans return a separation. -/
namespace GSD24.TightPrices
variable {X A Q : Type}

structure System (X A Q : Type) where
  step : A → X → X
  fee : A → Nat
  price : Q → Nat
  splits : Q → X → Prop

/-- A retained word followed by one retained separating test. -/
inductive Plan (s : System X A Q) (keepA : A → Prop) (keepQ : Q → Prop) : X → Nat → Prop
| read {q x} : keepQ q → s.splits q x → Plan s keepA keepQ x (s.price q)
| act {a x n} : keepA a → Plan s keepA keepQ (s.step a x) n → Plan s keepA keepQ x (s.fee a + n)

variable {s : System X A Q} {ka : A → Prop} {kq : Q → Prop}
abbrev Full (s : System X A Q) := Plan s (fun _ => True) (fun _ => True)

/-- The exact full-menu price specification. Off the live set b is immaterial. -/
structure Prices (s : System X A Q) (live : X → Prop) (b : X → Nat) : Prop where
  valid : ∀ {x n}, Full s x n → live x
  attain : ∀ {x}, live x → Full s x (b x)
  lower : ∀ {x n}, Full s x n → b x ≤ n

def Terminal (s : System X A Q) (kq : Q → Prop) (b : X → Nat) (x : X) :=
  ∃ q, kq q ∧ s.splits q x ∧ s.price q = b x

def Edge (s : System X A Q) (ka : A → Prop) (live : X → Prop) (b : X → Nat) (x : X) (a : A) :=
  ka a ∧ live (s.step a x) ∧ s.fee a + b (s.step a x) = b x

def Preserves (s : System X A Q) (ka : A → Prop) (kq : Q → Prop) (live : X → Prop) (b : X → Nat) :=
  ∀ x, live x → Plan s ka kq x (b x)

theorem forget_menu {x n} (p : Plan s ka kq x n) : Full s x n := by
  induction p with
  | read _ hit => exact .read True.intro hit
  | act _ _ ih => exact .act True.intro ih

variable {live : X → Prop} {b : X → Nat} (B : Prices s live b)

/-- Off the finite-price domain a restricted menu cannot create an answer;
    on it no retained experiment can beat the original minimum. -/
theorem retained_lower_bound {x n} (p : Plan s ka kq x n) : live x ∧ b x ≤ n :=
  ⟨B.valid (forget_menu p), B.lower (forget_menu p)⟩

private theorem tight_tail {a x n} (p : Plan s ka kq (s.step a x) n)
    (best : s.fee a + n = b x) : live (s.step a x) ∧ n = b (s.step a x) := by
  have h := retained_lower_bound B p
  have bound := B.lower (Plan.act (a:=a) (x:=x) True.intro (B.attain h.1))
  exact ⟨h.1, by omega⟩

theorem optimal_first_move {x n} (p : Plan s ka kq x n) (best : n = b x) :
    Terminal s kq b x ∨ ∃ a, Edge s ka live b x a ∧ Plan s ka kq (s.step a x) (b (s.step a x)) := by
  cases p with
  | read ok hit => exact Or.inl ⟨_,ok,hit,best⟩
  | @act a _ m ok tail =>
    have ⟨hl,hn⟩ := tight_tail B tail best
    exact Or.inr ⟨a,⟨ok,hl,hn ▸ best⟩,hn ▸ tail⟩

private theorem immediate {x} (t : Terminal s kq b x) : Plan s ka kq x (b x) := by
  obtain ⟨q,k,h,e⟩ := t
  exact e ▸ Plan.read k h

private theorem extend_tight {x a} (e : Edge s ka live b x a)
    (tail : Plan s ka kq (s.step a x) (b (s.step a x))) : Plan s ka kq x (b x) :=
  e.2.2 ▸ Plan.act e.1 tail

theorem positive_local_criterion (pos : ∀ a, ka a → 0 < s.fee a) :
    Preserves s ka kq live b ↔ ∀ x, live x → Terminal s kq b x ∨ ∃ a, Edge s ka live b x a := by
  constructor
  · intro keep x hl
    cases optimal_first_move B (keep x hl) rfl with
    | inl t => exact Or.inl t
    | inr h => obtain ⟨a,e,_⟩ := h; exact Or.inr ⟨a,e⟩
  · intro localMove
    have aux (n : Nat) : ∀ x, b x = n → live x → Plan s ka kq x (b x) := by
      induction n using Nat.strongInductionOn with
      | ind n ih =>
        intro x hn hl
        cases localMove x hl with
        | inl t => exact immediate t
        | inr nxt =>
          obtain ⟨a,e⟩ := nxt
          have he := e.2.2
          have hp := pos a e.1
          exact extend_tight e (ih (b (s.step a x)) (by omega) _ rfl e.2.1)
    exact fun x hl => aux (b x) x rfl hl

/-- Every nonempty subset of finite-price pairs has either a tight terminal
    or a tight retained step from inside the subset to outside it. -/
def ExitLaw (s : System X A Q) (ka : A → Prop) (kq : Q → Prop) (live : X → Prop) (b : X → Nat) :=
  ∀ W : X → Prop, (∃ x, W x) → (∀ x, W x → live x) →
    ∃ x, W x ∧ (Terminal s kq b x ∨ ∃ a, Edge s ka live b x a ∧ ¬ W (s.step a x))

private theorem exit_along_optimal {W : X → Prop} {x n} (p : Plan s ka kq x n) :
    n = b x → W x →
    ∃ z, W z ∧ (Terminal s kq b z ∨ ∃ a, Edge s ka live b z a ∧ ¬ W (s.step a z)) := by
  induction p with
  | read ok hit =>
    intro hn wx
    exact ⟨_,wx,Or.inl ⟨_,ok,hit,hn⟩⟩
  | @act a x m ok p ih =>
    intro hn wx
    have ⟨hl,hm⟩ := tight_tail B p hn
    by_cases inside : W (s.step a x)
    · exact ih hm inside
    · exact ⟨x,wx,Or.inr ⟨a,⟨ok,hl,hm ▸ hn⟩,inside⟩⟩

theorem zero_cost_exit_criterion : Preserves s ka kq live b ↔ ExitLaw s ka kq live b := by
  constructor
  · intro keep W nonempty subset
    obtain ⟨x,wx⟩ := nonempty
    exact exit_along_optimal B (keep x (subset x wx)) rfl wx
  · intro law x hx
    apply Classical.byContradiction
    intro no
    let W := fun y => live y ∧ ¬ Plan s ka kq y (b y)
    obtain ⟨z,wz,move⟩ := law W ⟨x,hx,no⟩ (fun _ hy => hy.1)
    cases move with
    | inl t => exact wz.2 (immediate t)
    | inr h =>
      obtain ⟨a,e,out⟩ := h
      apply wz.2
      apply extend_tight e
      exact Classical.byContradiction (fun hn => out ⟨e.2.1,hn⟩)

/-- A free identity action passes the local condition even though the only
    separating test (available in the full system) has not been retained. -/
theorem free_identity_counterexample :
    ∃ (s : System Unit Unit Unit) (live : Unit → Prop) (b : Unit → Nat),
      Prices s live b ∧
      (∀ x, live x → Terminal s (fun _ => False) b x ∨ ∃ a, Edge s (fun _ => True) live b x a) ∧
      ¬ Preserves s (fun _ => True) (fun _ => False) live b := by
  let sys : System Unit Unit Unit := ⟨fun _ x => x, fun _ => 0, fun _ => 0, fun _ _ => True⟩
  refine ⟨sys,fun _ => True, fun _ => 0, ?_, ?_, ?_⟩
  · exact ⟨fun _ => True.intro,fun _ => Plan.read (q:=()) True.intro True.intro,
      fun _ => Nat.zero_le _⟩
  · intro x _
    exact Or.inr ⟨(),True.intro,True.intro,rfl⟩
  · intro keep
    have impossible : ∀ {x n}, Plan sys (fun _ => True) (fun _ => False) x n → False := by
      intro x n p
      induction p with
      | read bad _ => exact bad
      | act _ _ ih => exact ih
    exact impossible (keep () True.intro)
end GSD24.TightPrices
