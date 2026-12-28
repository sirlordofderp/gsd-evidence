import SynchronizedCurve
import Mathlib.Tactic

-- T031. Exact classical reversible carrier cost, with all starts, fixed
-- readout and unit-cost words in the two menus of Batch 25.
namespace Review.Pair
open GSD25.SynchronizedCurve
variable {n H : ℕ} {S : Type} {aug : Bool}
def exec (u : Cmd n → Equiv.Perm S) (w : List (Cmd n)) (x : S) :=
  w.foldl (fun z a => u a z) x
def Good (aug : Bool) (H : ℕ) (e : State n → S)
    (u : Cmd n → Equiv.Perm S) (d : S → State n) :=
  ∀ x w, legal aug w → List.length w ≤ H → d (exec u w (e x)) = run w x

theorem lower [Fintype S] {e : State n → S} {u : Cmd n → Equiv.Perm S}
    {d : S → State n} (ok : Good aug H e u d) :
    2*n+n*H ≤ Fintype.card S := by
  classical
  have initial (x) : d (e x) = x := by
    simpa [run, exec] using ok x [] (by simp [legal]) (Nat.zero_le H)
  let R (i : Fin n) (h : ℕ) (z : S) := ∃ b w, legal aug w ∧ List.length w ≤ h ∧
    z = exec u w (e (i,b))
  have vis (i : Fin n) (h) (hl : h ≤ H) (z) (hz : R i h z) : (d z).1 = i := by
    obtain ⟨b,w,l,a,rfl⟩ := hz
    rw [ok _ _ l (le_trans a hl)]; rfl
  have many (i : Fin n) (h) (hl : h ≤ H) :
      ∃ A : Finset S, A.card = h+2 ∧ ∀ z ∈ A, R i h z := by
    induction h with
    | zero =>
      have ne : e (i,true) ≠ e (i,false) := by
        intro a; have b := congrArg d a; simp [initial] at b
      refine ⟨{e (i,true),e (i,false)},by simp [ne],?_⟩
      intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact ⟨true,[],by simp [legal],by simp,rfl⟩
      · exact ⟨false,[],by simp [legal],by simp,rfl⟩
    | succ h ih =>
      obtain ⟨A,hc,ha⟩ := ih (by omega)
      have step (z) (hz : z ∈ A) :
          R i (h+1) (u (some i) z) ∧ d (u (some i) z) = (i,false) := by
        obtain ⟨b,w,l,a,rfl⟩ := ha z hz
        have l' : legal aug (w ++ [some i]) := by
          intro c hmem
          rcases List.mem_append.mp hmem with hw|hw
          · exact l c hw
          · simp at hw; subst c; exact Or.inl rfl
        have a' : (w ++ [some i]).length ≤ h+1 := by simp; omega
        have t : u (some i) (exec u w (e (i,b))) =
            exec u (w ++ [some i]) (e (i,b)) := by simp [exec,List.foldl_append]
        refine ⟨⟨b,_,l',a',t⟩,?_⟩
        rw [t,ok _ _ l' (le_trans a' hl)]
        simp [run,hit]
        intro impossible
        have bad := impossible (some i) (Or.inr rfl)
        simp at bad
      have free : e (i,true) ∉ A.image (u (some i)) := by
        intro a
        obtain ⟨z,hz,he⟩ := Finset.mem_image.mp a
        have f := (step z hz).2
        rw [he,initial] at f; cases f
      refine ⟨insert (e (i,true)) (A.image (u (some i))),?_,?_⟩
      · rw [Finset.card_insert_of_not_mem free,Finset.card_image_of_injective _ (u _).injective,hc]
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact ⟨true,[],by simp [legal],by simp,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        exact (step y hy).1
  choose A ha hv using fun i => many i H le_rfl
  have dis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) A := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact ne ((vis i H le_rfl z (hv i z hi)).symm.trans (vis j H le_rfl z (hv j z hj)))
  have count := Finset.card_le_univ (Finset.univ.biUnion A)
  rw [Finset.card_biUnion dis] at count
  simpa [ha, Nat.mul_add,Nat.mul_comm,Nat.add_comm] using count

abbrev Label (n H : ℕ) := Fin n × Fin (H+2)
def rotate (H : ℕ) (x : Fin (H+2)) : Fin (H+2) :=
  ⟨if x.val = H+1 then 0 else x.val+1,by split <;> omega⟩
def shift (H : ℕ) (a : Cmd n) (x : Label n H) : Label n H :=
  (x.1, if hit a x.1 then rotate H x.2 else x.2)
noncomputable def perm (H : ℕ) (a : Cmd n) : Equiv.Perm (Label n H) :=
  Equiv.ofBijective (shift H a) (by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have eq : i = j := congrArg Prod.fst h
    subst j
    refine Prod.ext (by rfl) ?_
    change x = y
    have e := congrArg Prod.snd h
    cases f : hit a i
    · simpa [shift,f] using e
    · have k : rotate H x = rotate H y := by simpa [shift,f] using e
      have v := congrArg Fin.val k
      simp only [rotate] at v
      change x = y
      apply Fin.ext
      split_ifs at v <;> omega)

def encode (H : ℕ) (x : State n) : Label n H := (x.1,if x.2 then 0 else 1)
def decode (x : Label n H) : State n := (x.1, decide (x.2.val = 0))

theorem upper (n H : ℕ) (aug : Bool) :
    Good aug H (encode (n:=n) H) (perm H) decode ∧
    Fintype.card (Label n H) = 2*n+n*H := by
  have aux (w : List (Cmd n)) (z : Label n H) (bound : z.2.val+w.length ≤ H+1) :
      decode (exec (perm H) w z) = run w (decode z) := by
    induction w generalizing z with
    | nil => simp [exec,run]
    | cons a w ih =>
      simp only [List.length_cons] at bound
      change decode (exec (perm H) w (shift H a z)) = _
      have small : z.2.val ≠ H+1 := by omega
      rw [apply_word_cons,ih]
      · have e : decode (shift H a z) = applyOne a (decode z) := by
          cases f : hit a z.1 <;> simp [decode,shift,applyOne,f,rotate,small]
        rw [e]
      · cases f : hit a z.1 <;> simp [shift,f,rotate,small] <;> omega
  constructor
  · intro x w _ len
    have le : (encode H x).2.val ≤ 1 := by
      cases f : x.2 <;> simp [encode,f,Fin.val_one]
    rw [aux w _ (by omega)]
    have de : decode (encode H x) = x := by
      obtain ⟨i,b⟩ := x
      cases b <;> simp [encode,decode,Fin.val_one]
    rw [de]
  · simp [Label,Nat.mul_add,Nat.add_comm,Nat.mul_comm]
#print axioms lower
#print axioms upper
end Review.Pair
