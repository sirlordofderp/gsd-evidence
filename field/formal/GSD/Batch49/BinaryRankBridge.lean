import LexAccessOrder

namespace GSD.Batch49.BinaryRankBridge
open GSD.Batch48.LexAccessOrder

inductive Word : Nat → Type
  | nil : Word 0
  | cons : Bool → Word n → Word (n+1)

def rankNat : {n : Nat} → Word n → Nat
  | _, .nil => 0
  | n+1, .cons b x => if b then 2^n + rankNat x else rankNat x

def pairs : {n : Nat} → Word n → Word n → List (Bool × Bool)
  | _, .nil, .nil => []
  | _, .cons a x, .cons b y => (a,b) :: pairs x y

theorem rank_bound {n : Nat} (x : Word n) : rankNat x < 2^n := by
  induction x with
  | nil => decide
  | @cons n b x ih =>
    cases b <;> simp [rankNat, Nat.pow_succ] <;> omega

def rank {n : Nat} (x : Word n) : Fin (2^n) := ⟨rankNat x,rank_bound x⟩

theorem rank_injective (n : Nat) : Function.Injective (@rank n) := by
  suffices h : Function.Injective (@rankNat n) by
    intro x y e
    exact h (congrArg Fin.val e)
  intro x
  induction x with
  | nil =>
    intro y _
    cases y
    rfl
  | @cons n b x ih =>
    intro z h
    cases z with
    | cons c y =>
      have hx := rank_bound x
      have hy := rank_bound y
      cases b <;> cases c <;> simp [rankNat] at h
      · rw [ih h]
      · omega
      · omega
      · rw [ih h]

theorem rank_surjective (n : Nat) : Function.Surjective (@rank n) := by
  induction n with
  | zero =>
    intro z
    exact ⟨.nil, Fin.ext (by have h := z.isLt; change z.val < 1 at h; change 0 = z.val; omega)⟩
  | succ n ih =>
    intro z
    have hz : z.val < 2^n * 2 := by simpa only [Nat.pow_succ] using z.isLt
    by_cases h : z.val < 2^n
    · obtain ⟨x,hx⟩ := ih ⟨z.val,h⟩
      have hx' : rankNat x = z.val := congrArg Fin.val hx
      exact ⟨.cons false x, Fin.ext (by change rankNat x = z.val; exact hx')⟩
    · have hs : z.val - 2^n < 2^n := by omega
      obtain ⟨x,hx⟩ := ih ⟨z.val - 2^n,hs⟩
      have hx' : rankNat x = z.val - 2^n := congrArg Fin.val hx
      exact ⟨.cons true x, Fin.ext (by change 2^n + rankNat x = z.val; omega)⟩

theorem paired_eq_rank {n : Nat} (x y : Word n) :
    pairedLex (pairs x y) = decide (rank y ≤ rank x) := by
  change pairedLex (pairs x y) = decide (rankNat y ≤ rankNat x)
  induction x with
  | nil =>
    cases y
    decide
  | @cons n b x ih =>
    cases y with
    | cons c y =>
      have hx := rank_bound x
      have hy := rank_bound y
      cases b <;> cases c <;> simp [pairs, pairedLex, rankNat, ih] <;> omega

theorem interleaved_eq_rank {n : Nat} (x y : Word n) :
    run (pairs x y) (false,false) = decide (rank y ≤ rank x) :=
  (interleaved_correct (pairs x y)).trans (paired_eq_rank x y)

theorem binary_block_lower (n : Nat) (S : Type) [Fintype S]
    (store : Word n → S) (replay : S → Word n → Bool)
    (h : ∀ x y, replay (store x) y = pairedLex (pairs x y)) :
    2^n ≤ Fintype.card S := by
  classical
  let e := Equiv.ofBijective (@rank n) ⟨rank_injective n, rank_surjective n⟩
  apply ranked_block_lower n S (fun x => store (e.symm x))
    (fun s y => replay s (e.symm y))
  intro x y
  rw [h, paired_eq_rank]
  change decide (e (e.symm y) ≤ e (e.symm x)) = _
  simp

#print axioms rank_bound
#print axioms rank_injective
#print axioms rank_surjective
#print axioms paired_eq_rank
#print axioms interleaved_eq_rank
#print axioms binary_block_lower

end GSD.Batch49.BinaryRankBridge
