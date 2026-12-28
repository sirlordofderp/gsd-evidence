import FiniteHorizon
import GradedCapacity
import Mathlib.Data.Fintype.Sigma

/-! Finite deterministic logical system; all starts and words through the horizon.
The physical system uses one fixed permutation for each actual letter.
None below is truncation, not a command on the physical register. -/
namespace GSD35.HorizonFloor
open GSD6.Horizon
open GSD10.GradedCapacity
open scoped BigOperators

variable {X A V L : Type}
variable (s : A → X → X) (f : X → V)

noncomputable local instance rowsFinite [Fintype X] (k : ℕ) : Fintype (R s f k) :=
  Fintype.ofFinite _
noncomputable local instance rowsDec (k : ℕ) : DecidableEq (R s f k) := Classical.decEq _

private theorem rep_enc (k : ℕ) (q : R s f k) :
    enc s f k (rep s f k q) = q := Subtype.ext (Classical.choose_spec q.2)

def advance (a : Option A) (x : X) := a.elim x (fun t => s t x)
def prepend (a : Option A) (v : List A) := a.elim v (fun t => t::v)

private theorem next_eq (k : ℕ) (a : Option A) {x y : X}
    (h : enc s f (k+1) x = enc s f (k+1) y) :
    enc s f k (advance s a x) = enc s f k (advance s a y) := by
  apply Subtype.ext; funext v
  have len : (prepend a v.val).length ≤ k+1 := by
    cases a <;> simp [prepend] <;> omega
  have e := congrFun (congrArg Subtype.val h) ⟨prepend a v.val,len⟩
  cases a <;> exact e

noncomputable def arrow (k : ℕ) (a : Option A) (q : R s f (k+1)) : R s f k :=
  enc s f k (advance s a (rep s f (k+1) q))

theorem arrow_encode (k : ℕ) (a : Option A) (x : X) :
    arrow s f k a (enc s f (k+1) x) = enc s f k (advance s a x) :=
  next_eq s f k a (rep_enc s f (k+1) _)

theorem truncation_commutes (k : ℕ) (a : A) (q : R s f (k+2)) :
    arrow s f k none (arrow s f (k+1) (some a) q) =
    arrow s f k (some a) (arrow s f (k+1) none q) := by
  rw [← rep_enc s f (k+2) q]
  simp only [arrow_encode]
  rfl

noncomputable def count [Fintype X] [Fintype A] : (k h : ℕ) → R s f k → ℕ
  | _, 0 => fun _ => 1
  | k, h+1 => next (count (k+1) h) (arrow s f k)

structure Register (H : ℕ) (L : Type) where
  init : X → L
  perm : A → Equiv.Perm L
  out : L → V
  correct : Exact s f H init (fun a => perm a) out

variable {s f} {H : ℕ} (m : Register s f H L)

private theorem run_cat {Y : Type} (act : A → Y → Y) (w v : List A) (y : Y) :
    run act (w++v) y = run act v (run act w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons a _ ih => exact ih (act a y)

noncomputable def cell [Fintype L] (k h : ℕ) (q : R s f k) : Finset L := by
  classical
  exact Finset.univ.filter fun l => ∃ x w, w.length ≤ h ∧
    run (fun a => m.perm a) w (m.init x) = l ∧ enc s f k (run s w x) = q

private theorem mem_cell [Fintype L] {k h} {q : R s f k} {l : L} :
    l ∈ cell m k h q ↔ ∃ (x : X) (w : List A), w.length ≤ h ∧
      run (fun a => m.perm a) w (m.init x) = l ∧ enc s f k (run s w x) = q := by
  classical
  simp only [cell,Finset.mem_filter,Finset.mem_univ,true_and]

theorem reached_unique [Fintype L] {k h : ℕ} (budget : h+k ≤ H)
    {q r : R s f k} {l : L} (hq : l ∈ cell m k h q) (hr : l ∈ cell m k h r) : q = r := by
  obtain ⟨x,w,hw,hwl,rfl⟩ := (mem_cell m).mp hq
  obtain ⟨y,z,hz,hzl,rfl⟩ := (mem_cell m).mp hr
  apply Subtype.ext; funext v
  have ev (x0 : X) (p : List A) (hp : p.length ≤ h) :
      m.out (run (fun a => m.perm a) v.val (run (fun a => m.perm a) p (m.init x0))) =
      f (run s v.val (run s p x0)) := by
    have e := m.correct x0 (p++v.val) (by simp only [List.length_append]; omega)
    simpa only [run_cat] using e
  change f (run s v.val (run s w x)) = f (run s v.val (run s z y))
  rw [← ev x w hw, ← ev y z hz,hwl,hzl]

def push (a : Option A) : L → L := a.elim id (fun t => m.perm t)

private theorem push_injective (a : Option A) : Function.Injective (push m a) := by
  cases a with
  | none => exact Function.injective_id
  | some a => exact (m.perm a).injective

theorem sends_cells [Fintype L] (k h : ℕ) (a : Option A) (q : R s f (k+1)) {l : L}
    (hl : l ∈ cell m (k+1) h q) :
    push m a l ∈ cell m k (h+1) (arrow s f k a q) := by
  obtain ⟨x,w,hw,rfl,rfl⟩ := (mem_cell m).mp hl
  apply (mem_cell m).mpr
  rw [arrow_encode]
  cases a with
  | none => exact ⟨x,w,by omega,rfl,rfl⟩
  | some a => exact ⟨x,w++[a],by simpa using hw,by rw [run_cat]; rfl,by rw [run_cat]; rfl⟩

private theorem pack {P : Type} [Fintype P] (F : P → Finset L) (T : Finset L) (i : L → L)
    (hi : Function.Injective i) (hcol : ∀ {p q l}, l ∈ F p → l ∈ F q → p=q)
    (ht : ∀ {p l}, l ∈ F p → i l ∈ T) : ∑ p, (F p).card ≤ T.card := by
  let emb : (Σ p, ↥(F p)) → ↥T := fun j => ⟨i j.2.val,ht j.2.property⟩
  have inj : Function.Injective emb := by
    rintro ⟨p,u⟩ ⟨q,v⟩ eq
    have e : u.val=v.val := hi (congrArg Subtype.val eq)
    have same := hcol u.property (e.symm ▸ v.property)
    subst q
    exact congrArg (Sigma.mk p) (Subtype.ext e)
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective emb inj

theorem physical_load_bound [Fintype X] [Fintype A] [Fintype L] (k h : ℕ)
    (budget : h+(k+1) ≤ H) (a : Option A) (b : R s f k) :
    load (fun q => (cell m (k+1) h q).card) (arrow s f k) a b ≤
      (cell m k (h+1) b).card := by
  classical
  let F (q : R s f (k+1)) : Finset L := if arrow s f k a q = b then cell m (k+1) h q else ∅
  have spec {q l} : l ∈ F q ↔ arrow s f k a q = b ∧ l ∈ cell m (k+1) h q := by
    by_cases e : arrow s f k a q = b <;> simp [F,e]
  have pk := pack F (cell m k (h+1) b) (push m a) (push_injective m a)
    (fun hp hq => reached_unique m budget (spec.mp hp).2 (spec.mp hq).2)
    (fun hl => (spec.mp hl).1 ▸ sends_cells m k h a _ (spec.mp hl).2)
  unfold load
  convert pk using 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases e : arrow s f k a q = b <;> simp [F,e]

theorem count_le_reached [Fintype X] [Fintype A] [Fintype L] (k h : ℕ)
    (budget : h+k ≤ H) (b : R s f k) : count s f k h b ≤ (cell m k h b).card := by
  induction h generalizing k with
  | zero =>
    apply Finset.card_pos.mpr
    exact ⟨m.init (rep s f k b), (mem_cell m).mpr ⟨_,[],by simp,rfl,rep_enc s f k b⟩⟩
  | succ h ih =>
    apply (least _ _ _ _).mpr
    intro a
    have bud : h+(k+1) ≤ H := by omega
    apply le_trans _ (physical_load_bound m k h bud a b)
    unfold load
    apply Finset.sum_le_sum
    intro q _
    by_cases e : arrow s f k a q = b <;> simp only [e,if_true,if_false,le_refl]
    exact ih (k+1) bud q

theorem register_floor [Fintype X] [Fintype A] [Fintype L] :
    ∑ b, count s f 0 H b ≤ Fintype.card L := by
  have sumle := Finset.sum_le_sum (s:=Finset.univ)
    (fun b _ => count_le_reached m 0 H (by omega) b)
  have lab := pack (cell m 0 H) Finset.univ id Function.injective_id
    (fun hp hq => reached_unique m (by omega) hp hq) (fun _ => Finset.mem_univ _)
  exact sumle.trans (by simpa using lab)

theorem zero_attainment [Fintype X] [Fintype A] :
    Nonempty (Register s f 0 (R s f 0)) ∧ ∑ b, count s f 0 0 b = Fintype.card (R s f 0) := by
  constructor
  · refine ⟨⟨enc s f 0,fun _ => Equiv.refl _,fun r => r.val ⟨[],by simp⟩,?_⟩⟩
    intro x w hw
    have : w = [] := List.length_eq_zero.mp (by omega)
    subst w
    rfl
  · simp [count]

end GSD35.HorizonFloor
