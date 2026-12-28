import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace Genesis.RunResidual
-- A nonempty prefix is its first bit and n subsequent bits.
abbrev State := Nat × Bool
def step (s : State) (b : Bool) : State := (if b = s.2 then s.1 else s.1+1, b)
def read (s : State) : List Bool → State
  | [] => s
  | b :: bs => read (step s b) bs

theorem read_append (s : State) (a b : List Bool) :
    read s (a++b) = read (read s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons h _tl ih => exact ih (step s h)

theorem read_bound (s : State) (a : List Bool) : (read s a).1 ≤ s.1 + a.length := by
  induction a generalizing s with
  | nil => simp [read]
  | cons h tl ih =>
    have hh := ih (step s h)
    simp only [read, List.length_cons]
    have upper : (step s h).1 ≤ s.1+1 := by
      simp only [step]; split <;> omega
    omega

theorem realize (n k : Nat) (h : k ≤ n) (b : Bool) :
    ∃ (a : Bool) (xs : List Bool), xs.length = n ∧ read (0,a) xs = (k,b) := by
  induction n generalizing k b with
  | zero =>
    have : k=0 := by omega
    exact ⟨b,[],rfl, by simp [this, read]⟩
  | succ n ih =>
    cases k with
    | zero =>
      obtain ⟨a,xs,hl,hs⟩ := ih 0 (Nat.zero_le _) b
      exact ⟨a,xs++[b],by simp [hl],by simp [read_append,hs,read,step]⟩
    | succ k =>
      obtain ⟨a,xs,hl,hs⟩ := ih k (by omega) (!b)
      exact ⟨a,xs++[b],by simp [hl],by cases b <;> simp_all [read_append,read,step]⟩

def suffix (l : Nat) (b : Bool) : List Bool := List.replicate (l+1) b

theorem read_fixed (k : Nat) (b : Bool) (l : Nat) :
    read (k,b) (List.replicate l b) = (k,b) := by
  induction l with
  | zero => rfl
  | succ n ih => simpa [List.replicate,read,step] using ih

theorem const_test (s : State) (b : Bool) (l : Nat) :
    read s (suffix l b) = step s b := by
  simp only [suffix,List.replicate,read,step,read_fixed]

theorem exact_residual (s r : State) (l : Nat) :
    (∀ xs : List Bool, xs.length = l+1 → (read s xs).1 = (read r xs).1) ↔ s = r := by
  constructor
  · intro h
    have ht := h (suffix l true) (by simp [suffix])
    have hf := h (suffix l false) (by simp [suffix])
    rw [const_test,const_test] at ht hf
    obtain ⟨j,x⟩ := s; obtain ⟨k,y⟩ := r
    cases x <;> cases y <;> simp_all [step] <;> omega
  · rintro rfl xs _; rfl

def key (n : Nat) (a : Bool) (xs : List Bool) (hlen : xs.length = n) : Fin (n+1) × Bool :=
  let s := read (0,a) xs
  (⟨s.1,by have h := read_bound (0,a) xs; change (read (0,a) xs).1 < n+1; simpa [hlen,Nat.lt_succ_iff] using h⟩,s.2)

theorem exact_capacity (n l : Nat) (S : Type*) :
    (∃ (enc : Bool → List Bool → S) (dec : S → List Bool → Nat),
     ∀ a xs ys, xs.length = n → ys.length = l+1 →
     dec (enc a xs) ys = (read (0,a) (xs++ys)).1 + 1) ↔
    Nonempty ((Fin (n+1) × Bool) ↪ S) := by
  classical
  constructor
  · rintro ⟨enc,dec,h⟩
    have rep (s : Fin (n+1) × Bool) := realize n s.1.val (by omega) s.2
    choose a xs hx hread using rep
    refine ⟨⟨fun s => enc (a s) (xs s), ?_⟩⟩
    intro s t eq
    have er := (exact_residual ((s.1:Nat),s.2) ((t.1:Nat),t.2) l).1 (by
      intro ys hy
      have hs := h (a s) (xs s) ys (hx s) hy
      have ht := h (a t) (xs t) ys (hx t) hy
      change enc (a s) (xs s) = enc (a t) (xs t) at eq
      rw [eq,ht] at hs
      simpa [read_append,hread] using hs.symm)
    exact Prod.ext (Fin.ext (congrArg Prod.fst er)) (congrArg (fun w : State => w.2) er)
  · rintro ⟨e⟩
    let enc (a : Bool) (xs : List Bool) := if h : xs.length = n then e (key n a xs h) else e (0,false)
    let recov (v : S) := Function.invFun e v
    refine ⟨enc, fun v ys => (read (((recov v).1:Nat), (recov v).2) ys).1 + 1, ?_⟩
    intro a xs ys hx _
    have left : ∀ u, recov (e u) = u := Function.leftInverse_invFun e.injective
    simp [enc,hx,left,key,read_append]

theorem state_count (n : Nat) : Fintype.card (Fin (n+1) × Bool) = 2*(n+1) := by
  simp [Fintype.card_prod,Nat.mul_comm]

-- At the terminal cut there is no unread symbol; the last bit need not be retained.
theorem terminal_capacity (n : Nat) (S : Type*) :
    (∃ (enc : Bool → List Bool → S) (dec : S → Nat),
      ∀ a xs, xs.length = n → dec (enc a xs) = (read (0,a) xs).1 + 1) ↔
      Nonempty (Fin (n+1) ↪ S) := by
  classical
  constructor
  · rintro ⟨enc,dec,h⟩
    have rep (k : Fin (n+1)) := realize n k.val (by omega) false
    choose a xs hx hs using rep
    refine ⟨⟨fun k => enc (a k) (xs k), ?_⟩⟩
    intro k j e
    have he := congrArg dec e
    change dec (enc (a k) (xs k)) = dec (enc (a j) (xs j)) at he
    rw [h _ _ (hx k),h _ _ (hx j),hs k,hs j] at he
    exact Fin.ext (Nat.add_right_cancel he)
  · rintro ⟨e⟩
    let enc (a : Bool) (xs : List Bool) := if h : xs.length = n then e (key n a xs h).1 else e 0
    have left : ∀ k, Function.invFun e (e k) = k := Function.leftInverse_invFun e.injective
    refine ⟨enc,fun s => (Function.invFun e s).val + 1,?_⟩
    intro a xs hx
    simp [enc,hx,left,key]

end Genesis.RunResidual

#print axioms Genesis.RunResidual.read_append
#print axioms Genesis.RunResidual.read_bound
#print axioms Genesis.RunResidual.realize
#print axioms Genesis.RunResidual.read_fixed
#print axioms Genesis.RunResidual.const_test
#print axioms Genesis.RunResidual.exact_residual
#print axioms Genesis.RunResidual.exact_capacity
#print axioms Genesis.RunResidual.state_count
#print axioms Genesis.RunResidual.terminal_capacity
