import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finite.Basic

/-! BRG-019: exact retained width in a fixed input order with a public layer.
The complete input is a list in that order; the actual machine sees only the
next bit, the clock and its retained state. There is a final retained answer. -/
namespace GSD37.PublicClock
noncomputable section

abbrev Bits (i : ℕ) := {p : List Bool // p.length = i}
abbrev Code (b : ℕ) := Fin b → Bool

instance (i : ℕ) : Finite (Bits i) := by
  apply Finite.of_surjective (fun g : Fin i → Bool => (⟨List.ofFn g, by simp⟩ : Bits i))
  rintro ⟨p, hp⟩
  subst i
  exact ⟨p.get, Subtype.ext (List.ofFn_get p)⟩

def zero (i : ℕ) : Bits i := ⟨List.replicate i false, by simp⟩

def extend {i : ℕ} (p : Bits i) (b : Bool) : Bits (i+1) :=
  ⟨p.1 ++ [b], by simp [p.2]⟩

def prepend {n i : ℕ} (h : i < n) (b : Bool) (s : Bits (n-(i+1))) : Bits (n-i) :=
  ⟨b :: s.1, by simp [s.2]; omega⟩

variable {Y : Type} (f : List Bool → Y) (n : ℕ)

def residual (i : ℕ) (p : Bits i) (s : Bits (n-i)) := f (p.1 ++ s.1)

def Rows (i : ℕ) := Set.range (residual f n i)

def row (i : ℕ) (p : Bits i) : Rows f n i := ⟨residual f n i p, p, rfl⟩

instance (i : ℕ) : Nonempty (Rows f n i) := ⟨row f n i (zero i)⟩

instance (i : ℕ) : Fintype (Rows f n i) :=
  @Fintype.ofFinite _ (Finite.of_surjective (row f n i) (by rintro ⟨g, p, rfl⟩; exact ⟨p,rfl⟩))

/-- Restriction of the next unseen bit yields a genuine successor row. -/
def restrict (i : ℕ) (h : i < n) (r : Rows f n i) (b : Bool) : Rows f n (i+1) :=
  ⟨fun s => r.1 (prepend h b s), by
    rcases r with ⟨g,p,rfl⟩
    refine ⟨extend p b, ?_⟩
    funext s
    simp [residual, extend, prepend, List.append_assoc]⟩

theorem restrict_row (i : ℕ) (h : i < n) (p : Bits i) (b : Bool) :
    restrict f n i h (row f n i p) b = row f n (i+1) (extend p b) := by
  apply Subtype.ext
  funext s
  simp [restrict, row, residual, prepend, extend, List.append_assoc]

/-- A total deterministic state update has no input besides the current
public layer, the retained state, and the newly arriving bit. -/
structure Stream (Y : Type) (L : Type) where
  init : L
  next : ℕ → L → Bool → L
  read : L → Y

def run {L : Type} (next : ℕ → L → Bool → L) (i : ℕ) (x : L) : List Bool → L
  | [] => x
  | b :: bs => run next (i+1) (next i x b) bs

theorem run_append {L : Type} (next : ℕ → L → Bool → L)
    (i : ℕ) (x : L) (p s : List Bool) :
    run next i x (p ++ s) = run next (i+p.length) (run next i x p) s := by
  induction p generalizing i x with
  | nil => simp [run]
  | cons b p ih =>
    simp only [List.cons_append, run]
    change run next (i+1) (next i x b) (p ++ s) = _
    rw [ih, show i+1+p.length = i+(b::p).length by simp; omega]

def Exact {L : Type} (m : Stream Y L) : Prop :=
  ∀ x : Bits n, m.read (run m.next 0 m.init x.1) = f x.1

theorem common_suffix {L : Type} (m : Stream Y L) (hm : Exact f n m)
    (i : ℕ) (hi : i ≤ n) (p q : Bits i)
    (h : run m.next 0 m.init p.1 = run m.next 0 m.init q.1) :
    row f n i p = row f n i q := by
  apply Subtype.ext
  funext s
  let ps : Bits n := ⟨p.1 ++ s.1, by simp [p.2,s.2]; omega⟩
  let qs : Bits n := ⟨q.1 ++ s.1, by simp [q.2,s.2]; omega⟩
  change f (p.1 ++ s.1) = f (q.1 ++ s.1)
  rw [← hm ps, ← hm qs]
  simp only [ps, qs, run_append, p.2, q.2, h]

theorem lower_card {L : Type} [Fintype L] (m : Stream Y L) (hm : Exact f n m)
    (i : ℕ) (hi : i ≤ n) : Fintype.card (Rows f n i) ≤ Fintype.card L := by
  let p (r : Rows f n i) : Bits i := Classical.choose r.2
  have hp (r : Rows f n i) : row f n i (p r) = r :=
    Subtype.ext (Classical.choose_spec r.2)
  apply Fintype.card_le_of_injective (fun r => run m.next 0 m.init (p r).1)
  intro r t h
  rw [← hp r, ← hp t]
  exact common_suffix f n m hm i hi (p r) (p t) h

/-- Embed each row alphabet independently in a shared physical code alphabet.
Decode by the current layer, so unused labels can be handled arbitrarily. -/
def padded {L : Type} (enc : ∀ i : ℕ, i ≤ n → Rows f n i ↪ L) : Stream Y L :=
  ⟨enc 0 (Nat.zero_le _) (row f n 0 ⟨[],rfl⟩),
   fun i c b => if h : i < n then
      enc (i+1) (by omega) (restrict f n i h (Function.invFun (enc i h.le) c) b)
    else c,
   fun c => (Function.invFun (enc n (Nat.le_refl _)) c).1 (zero (n-n))⟩

theorem padded_run {L : Type} (enc : ∀ i : ℕ, i ≤ n → Rows f n i ↪ L)
    (p : List Bool) (i : ℕ) (hi : p.length = i) (hp : i ≤ n) :
    run (padded f n enc).next 0 (padded f n enc).init p =
      enc i hp (row f n i ⟨p,hi⟩) := by
  induction p using List.reverseRecOn generalizing i with
  | nil => subst i; rfl
  | append_singleton p b ih =>
    have hix : i = p.length+1 := by simpa using hi.symm
    cases hix
    have hh : p.length < n := by omega
    have H : (padded f n enc).next p.length
        (enc p.length hh.le (row f n p.length ⟨p,rfl⟩)) b =
        enc (p.length+1) hp (row f n (p.length+1) (extend ⟨p,rfl⟩ b)) := by
      simp only [padded]
      rw [dif_pos hh, Function.leftInverse_invFun (enc p.length hh.le).injective,
        restrict_row]
    simpa only [run_append, Nat.zero_add, run, ih p.length rfl hh.le, extend] using H

theorem padded_exact {L : Type} (enc : ∀ i : ℕ, i ≤ n → Rows f n i ↪ L) :
    Exact f n (padded f n enc) := by
  rintro ⟨p,hp⟩
  change (padded f n enc).read (run (padded f n enc).next 0 (padded f n enc).init p) = f p
  subst n
  rw [padded_run f p.length enc p p.length rfl (Nat.le_refl _)]
  simp only [padded]
  rw [Function.leftInverse_invFun (enc p.length (Nat.le_refl _)).injective]
  simp [row, residual, zero]

def count (i : ℕ) : ℕ := Fintype.card (Rows f n i)
def width (i : ℕ) : ℕ := Nat.clog 2 (count f n i)
def peak : ℕ := (Finset.range (n+1)).sup (width f n)

theorem code_card (b : ℕ) : Fintype.card (Code b) = 2^b := by
  simp [Code, Fintype.card_fun]

theorem layer_bits (i b : ℕ) :
    count f n i ≤ 2^b ↔ width f n i ≤ b :=
  Nat.le_pow_iff_clog_le (by decide : 1 < (2:ℕ))

/-- The width bound is simultaneous: any valid width bound must dominate every
cut, and padding the canonical rows attains the maximum with no extra state. -/
theorem peak_feasible (b : ℕ) :
    (∃ m : Stream Y (Code b), Exact f n m) ↔ peak f n ≤ b := by
  rw [peak, Finset.sup_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨m, hm⟩ i hi
    apply (layer_bits f n i b).mp
    simpa only [count, code_card] using lower_card f n m hm i hi
  · intro h
    have he (i : ℕ) (hi : i ≤ n) :
        Nonempty (Rows f n i ↪ Code b) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [code_card]
      exact (layer_bits f n i b).mpr (h i hi)
    let e (i : ℕ) (hi : i ≤ n) := Classical.choice (he i hi)
    exact ⟨padded f n e, padded_exact f n e⟩

theorem peak_minimum :
    (∃ m : Stream Y (Code (peak f n)), Exact f n m) ∧
      ∀ b, (∃ m : Stream Y (Code b), Exact f n m) → peak f n ≤ b :=
  ⟨(peak_feasible f n _).mpr le_rfl, fun b => (peak_feasible f n b).mp⟩

def first : List Bool → Bool
  | b :: _ => b
  | [] => false

def second : List Bool → Bool
  | _ :: b :: _ => b
  | _ => false

def singleton (b : Bool) : Bits 1 := ⟨[b],rfl⟩

theorem one_bit (p : Bits 1) : ∃ b, p = singleton b := by
  rcases p with ⟨p,hp⟩
  cases p with
  | nil => simp at hp
  | cons b tail =>
    cases tail with
    | nil => exact ⟨b,rfl⟩
    | cons b' rest => simp at hp

/-- Project one named coordinate under two arrival orders. The task is unchanged
on the named product, but the number of residual rows at the first cut changes. -/
theorem order_changes_rows :
    (∀ x y, first [x,y] = second [y,x]) ∧
      count first 2 1 = 2 ∧ count second 2 1 = 1 := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · have h : Function.Bijective (fun b : Bool => row first 2 1 (singleton b)) := by
      constructor
      · intro a b hab
        exact congrArg (fun x : Rows first 2 1 => x.1 (singleton false)) hab
      · rintro ⟨r,p,rfl⟩
        obtain ⟨b,rfl⟩ := one_bit p
        exact ⟨b,rfl⟩
    exact (Fintype.card_congr (Equiv.ofBijective _ h)).symm.trans Fintype.card_bool
  · have h : Function.Bijective (fun _ : Unit => row second 2 1 (singleton false)) := by
      refine ⟨fun x y _ => Subsingleton.elim x y, ?_⟩
      rintro ⟨r,p,rfl⟩
      obtain ⟨b,rfl⟩ := one_bit p
      refine ⟨(), Subtype.ext ?_⟩
      funext q
      obtain ⟨a,rfl⟩ := one_bit q
      rfl
    simpa [count] using (Fintype.card_congr (Equiv.ofBijective _ h)).symm

/-- A fixed nonconstant first-coordinate projection retains one bit at both
of its last two layers, but its installed peak remains exactly one bit. -/
theorem peak_not_sum :
    width first 2 1 = 1 ∧ width first 2 2 = 1 ∧ peak first 2 = 1 := by
  have h1 : width first 2 1 = 1 := by rw [width, order_changes_rows.2.1]; decide
  let m : Stream Bool (Code 1) :=
    ⟨fun _ => false, fun i c b => if i = 0 then fun _ => b else c, fun c => c 0⟩
  have hm : Exact first 2 m := by
    rintro ⟨p,hp⟩
    cases p with
    | nil => simp at hp
    | cons x p =>
      cases p with
      | nil => simp at hp
      | cons y p =>
        cases p with
        | nil => rfl
        | cons z p => simp at hp
  have ht : peak first 2 ≤ 1 := (peak_feasible first 2 1).mp ⟨m,hm⟩
  have he (i : ℕ) (hi : i ≤ 2) : width first 2 i ≤ peak first 2 := by
    exact Finset.le_sup (f := width first 2) (Finset.mem_range.mpr (by omega))
  have h2 : 1 ≤ width first 2 2 := by
    by_contra hh
    have hw : width first 2 2 ≤ 0 := by omega
    have hc := (layer_bits first 2 2 0).mpr hw
    have hj : Function.Injective (fun b : Bool =>
        row first 2 2 ⟨[b,false],rfl⟩) := by
      intro a b h
      exact congrArg (fun r : Rows first 2 2 => r.1 (zero 0)) h
    have hk : 2 ≤ count first 2 2 := by
      simpa [count] using Fintype.card_le_of_injective _ hj
    omega
  exact ⟨h1, le_antisymm ((he 2 le_rfl).trans ht) h2,
    le_antisymm ht (by simpa [h1] using he 1 (by decide))⟩

end
end GSD37.PublicClock
